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

public import Papers.arxiv_2112_12769.BpcPricing
public import PaperLib.Optimization.IntegerProgramming.BranchCut

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch-Price-and-Cut Separation, Valid Cutting Planes, and Branching

Formalization of Sections 4.3.2–4.3.3 (`content.tex:465-512`) of Subramanyam, Cokyasar, Larson,
and Stinson, *Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large
Metropolitan Network* (`arXiv:2112.12769v2`, `content.tex`):

- **Path-growing IPEC separation** (`content.tex:469-484`):
  positive-flow subgraph `ipecFlow`, DFS prefix invariant `IsIpecGrownPrefix`, finiteness bound
  `ipecGrownPrefix_length_le`, and exact violation certificate `violates_ipec_of_isIpecGrownPrefix`.
- **Rounded capacity inequalities** (`content.tex:485-488`):
  `SatisfiesRoundedCapacityCut` and validity `IsSetPartFeasible.satisfiesRoundedCapacityCut` for
  every customer subset `S ⊆ customerNodes n`.
- **Strengthening inequality `(eq:str_ineq)`** (`content.tex:489-495`):
  `SatisfiesStrengtheningIneq`, validity `IsSetPartFeasible.satisfiesStrengtheningIneq`, and
  strict LP cut separation `baselineDemo_exists_lpFeasible_not_satisfiesStrengtheningIneq`.
- **Route enumeration, branching variables, and branch-and-cut tree bound** (`content.tex:499-512`):
  integrality of primary customer-mode branching variables `customerModeVar` and secondary
  arc-flow branching variables `arcFlowVar`, reduced-cost route elimination
  `route_inactive_of_reducedCost_gt_gap`, and `BranchCutTree` size bound
  `bpcPrimaryBranchTree_nodeCount_le`.

## Main declarations

- **IPEC separation**: `ipecFlow`, `ipecFlow_eq_sum`, `IsIpecGrownPrefix`,
  `ipecGrownPrefix_length_le`, `violates_ipec_of_isIpecGrownPrefix`.
- **Rounded capacity & strengthening cuts**: `SatisfiesRoundedCapacityCut`,
  `IsSetPartFeasible.satisfiesRoundedCapacityCut`, `SatisfiesStrengtheningIneq`,
  `IsSetPartFeasible.satisfiesStrengtheningIneq`,
  `baselineDemo_exists_lpFeasible_not_satisfiesStrengtheningIneq`.
- **Route enumeration & branching**: `customerModeVar`, `arcFlowVar`,
  `sum_customerModeVar_eq_one`, `customerModeVar_binary_of_isSetPartFeasible`,
  `arcFlowVar_binary_of_isSetPartFeasible`, `route_inactive_of_reducedCost_gt_gap`,
  `bpcPrimaryBranchTree_nodeCount_le`.

## Source correspondence

- `content.tex`:
  - Section 4.3.2 (`\label{sec:cutting_planes}`, lines 465–496): IPEC path-growing separation,
    rounded capacity inequalities, and strengthening inequality `\label{eq:str_ineq}`.
  - Section 4.3.3 (lines 499–512): route enumeration reduced-cost bound and hierarchical
    branching.
-/

public section

namespace Papers.arxiv_2112_12769

/-! ### Section 4.3.2: Cutting Planes and Separation (`content.tex:465-496`) -/

section CuttingPlanesAndSeparation

variable {n : ℕ}

/-- Classical `.nonEV` flow `x^*_{ij} = \sum_{r \in \mathcal{R}^{ng}} \beta_{ijr} \lambda^*_{rk_g}`
on `(i, j) \in \mathcal{A}` and `0` otherwise (`content.tex:476-480`). -/
@[expose] noncomputable def ipecFlow (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i j : Fin (n + 2)) : ℝ := by
  classical
  exact if N.graph.Adj i j then
    ∑ r ∈ ngRouteFinset hN ng, (arcVisits i j r : ℝ) * lam r .nonEV
  else 0

/-- Definitional unfolding of `ipecFlow`. -/
lemma ipecFlow_def (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i j : Fin (n + 2)) :
    ipecFlow N hN ng lam i j = by
      classical
      exact if N.graph.Adj i j then
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits i j r : ℝ) * lam r .nonEV
      else 0 := rfl

/-- On any pair `(i, j)`, `ipecFlow` equals the unrestricted `ngRouteFinset` sum because
non-arcs never appear in `arcPairs r` for `r ∈ ngRouteFinset hN ng`. -/
theorem ipecFlow_eq_sum (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i j : Fin (n + 2)) :
    ipecFlow N hN ng lam i j =
      ∑ r ∈ ngRouteFinset hN ng, (arcVisits i j r : ℝ) * lam r .nonEV := by
  classical
  rw [ipecFlow_def]
  split_ifs with hadj
  · rfl
  · symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_ng := (mem_ngRouteFinset_iff hN ng).mp hr
    rw [arcVisits_eq_zero_of_not_adj hr_ng.isDepotPath.isChain hadj, Nat.cast_zero, zero_mul]

/-- Prefix path invariant for the DFS IPEC path-growing separation procedure
(`content.tex:481-483`): `p` starts at `originDepot n`, is elementary (`p.Nodup`), uses only
strictly positive `ipecFlow` arcs, and has total transitive-closure flow strictly exceeding
`|A_p| - 1`. -/
@[expose] def IsIpecGrownPrefix (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (p : List (Fin (n + 2))) : Prop :=
  2 ≤ p.length ∧ p.head? = some (originDepot n) ∧ p.Nodup ∧
    (∀ e ∈ arcPairs p, 0 < ipecFlow N hN ng lam e.1 e.2) ∧
    ((arcPairs p).length : ℝ) - 1 <
      ∑ e ∈ pathClosureArcs N p, ipecFlow N hN ng lam e.1 e.2

/-- Definitional unfolding of `IsIpecGrownPrefix`. -/
lemma isIpecGrownPrefix_def (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (p : List (Fin (n + 2))) :
    IsIpecGrownPrefix N hN ng lam p =
      (2 ≤ p.length ∧ p.head? = some (originDepot n) ∧ p.Nodup ∧
        (∀ e ∈ arcPairs p, 0 < ipecFlow N hN ng lam e.1 e.2) ∧
        ((arcPairs p).length : ℝ) - 1 <
          ∑ e ∈ pathClosureArcs N p, ipecFlow N hN ng lam e.1 e.2) := rfl

@[simp, grind =] theorem isIpecGrownPrefix_iff {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    {ng : NgSets n} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    {p : List (Fin (n + 2))} :
    IsIpecGrownPrefix N hN ng lam p ↔
      2 ≤ p.length ∧ p.head? = some (originDepot n) ∧ p.Nodup ∧
        (∀ e ∈ arcPairs p, 0 < ipecFlow N hN ng lam e.1 e.2) ∧
        ((arcPairs p).length : ℝ) - 1 <
          ∑ e ∈ pathClosureArcs N p, ipecFlow N hN ng lam e.1 e.2 := Iff.rfl

/-- Every path grown by the IPEC DFS procedure has length at most `n + 2` (finiteness of search). -/
theorem ipecGrownPrefix_length_le {N : ReevrpNetwork n} {hN : N.IsWellFormed} {ng : NgSets n}
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ} {p : List (Fin (n + 2))}
    (hp : IsIpecGrownPrefix N hN ng lam p) : p.length ≤ n + 2 := by
  simpa using hp.2.2.1.length_le_card

/-- **IPEC path-growing separation correctness (`content.tex:482-484`)**: when a grown path `p`
reaches `destDepot n` with `pathDist N p ≤ N.evRange`, `p` is an elementary depot path whose
IPEC `(eq:ipec)` is strictly violated at `lam`. -/
theorem violates_ipec_of_isIpecGrownPrefix {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    {ng : NgSets n} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    {p : List (Fin (n + 2))} (hp : IsIpecGrownPrefix N hN ng lam p)
    (hlast : p.getLast? = some (destDepot n)) :
    N.IsDepotPath p ∧ p.Nodup ∧
      ((arcPairs p).length : ℝ) - 1 <
        ∑ e ∈ pathClosureArcs N p,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV := by
  classical
  have hhead : p.head? = some (originDepot n) := hp.2.1
  have hnodup : p.Nodup := hp.2.2.1
  have hlen3 : 3 ≤ p.length := by
    by_contra hlt
    have hlen2 : p.length = 2 := by have := hp.1; omega
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen2
    have ha : a = originDepot n := by simpa using hhead
    have hb : b = destDepot n := by simpa using hlast
    subst ha; subst hb
    have hpos := hp.2.2.2.1 (originDepot n, destDepot n) (by simp)
    rw [ipecFlow_def] at hpos
    simp [hN.not_adj_origin_dest] at hpos
  have hadj : ∀ e ∈ arcPairs p, N.graph.Adj e.1 e.2 := by
    intro e he
    have hpos := hp.2.2.2.1 e he
    rw [ipecFlow_def] at hpos
    by_contra hnadj
    simp [hnadj] at hpos
  have hchain : p.IsChain N.graph.Adj := by
    clear hhead hlast hlen3 hp hnodup
    induction p with
    | nil => exact .nil
    | cons a t ih =>
      rcases t with _ | ⟨b, t'⟩
      · exact .singleton a
      · rw [arcPairs_cons_cons] at hadj
        exact .cons_cons (hadj (a, b) List.mem_cons_self)
          (ih fun e he ↦ hadj e (List.mem_cons_of_mem _ he))
  have hp_ne : p ≠ [] := fun h ↦ by simp [h] at hhead
  have hdp : N.IsDepotPath p := by
    refine ⟨hlen3, hhead, hlast, fun v hv ↦ ?_, hchain⟩
    have hp0 : p[0]'(List.length_pos_of_ne_nil hp_ne) = originDepot n := by
      rw [← List.head_eq_getElem hp_ne]
      exact Option.some.inj ((List.head?_eq_some_head hp_ne).symm.trans hhead)
    have hplast : p[p.length - 1]'(by omega) = destDepot n := by
      rw [← List.getLast_eq_getElem hp_ne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hp_ne).symm.trans hlast)
    have hdrop_eq : p.tail.dropLast = (p.drop 1).take (p.length - 2) := by
      cases p with
      | nil => exact absurd rfl hp_ne
      | cons a t => simp [List.dropLast_eq_take]
    rw [pathInterior_def, hdrop_eq] at hv
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.length_take, List.length_drop] at hk_lt
    have hk_bound : k < p.length - 2 := by omega
    simp only [List.getElem_take, List.getElem_drop]
    refine mem_customerNodes_iff.mpr ⟨fun h0 ↦ ?_, fun hd ↦ ?_⟩
    · have hinj := (List.Nodup.getElem_inj_iff hnodup).mp (h0.trans hp0.symm)
      omega
    · have hinj := (List.Nodup.getElem_inj_iff hnodup).mp (hd.trans hplast.symm)
      omega
  have hviol :
      ((arcPairs p).length : ℝ) - 1 <
        ∑ e ∈ pathClosureArcs N p,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV := by
    have hrew :
        (∑ e ∈ pathClosureArcs N p, ipecFlow N hN ng lam e.1 e.2) =
          ∑ e ∈ pathClosureArcs N p,
            ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV :=
      Finset.sum_congr rfl fun e _ ↦ ipecFlow_eq_sum N hN ng lam e.1 e.2
    linarith [hp.2.2.2.2]
  exact ⟨hdp, hnodup, hviol⟩

/-- Rounded capacity inequality (`content.tex:486-488`) for customer subset `S ⊆ \mathcal{V}_C`:
`\sum_{(i,j) \in A \cap (S \times S)} \sum_{k,r} \beta_{ijr} \lambda_{rk} \le
|S| - \lceil \sum_{i \in S} q_i / Q \rceil`. -/
@[expose] noncomputable def SatisfiesRoundedCapacityCut (N : ReevrpNetwork n) (hN : N.IsWellFormed)
    (ng : NgSets n) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ)
    (S : Finset (Fin (n + 2))) : Prop :=
  (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
    ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) ≤
    (S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ)

/-- Definitional unfolding of `SatisfiesRoundedCapacityCut`. -/
lemma satisfiesRoundedCapacityCut_def (N : ReevrpNetwork n) (hN : N.IsWellFormed)
    (ng : NgSets n) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ)
    (S : Finset (Fin (n + 2))) :
    SatisfiesRoundedCapacityCut N hN ng lam S =
      ((∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) ≤
        (S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ)) := rfl

private lemma mem_of_mem_arcPairs_endpoints {r : List (Fin (n + 2))} {u v : Fin (n + 2)}
    (h : (u, v) ∈ arcPairs r) : u ∈ r ∧ v ∈ r := by
  induction r with
  | nil => simp at h
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp at h
    · rw [arcPairs_cons_cons, List.mem_cons] at h
      rcases h with hpair | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨hu, hv⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma arcPairs_unique_out_nodup {r : List (Fin (n + 2))} (hr_nodup : r.Nodup)
    {u v₁ v₂ : Fin (n + 2)} (h₁ : (u, v₁) ∈ arcPairs r) (h₂ : (u, v₂) ∈ arcPairs r) :
    v₁ = v₂ := by
  induction r with
  | nil => simp at h₁
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp at h₁
    · rw [List.nodup_cons] at hr_nodup; rw [arcPairs_cons_cons, List.mem_cons] at h₁ h₂
      rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
      · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
        exact absurd (mem_of_mem_arcPairs_endpoints h2).1 hr_nodup.1
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h2
        exact absurd (mem_of_mem_arcPairs_endpoints h1).1 hr_nodup.1
      · exact ih hr_nodup.2 h1 h2

private lemma idxOf_lt_of_mem_arcPairs {r : List (Fin (n + 2))} (hr_nodup : r.Nodup)
    {u v : Fin (n + 2)} (h : (u, v) ∈ arcPairs r) : List.idxOf u r < List.idxOf v r := by
  induction r with
  | nil => simp at h
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp at h
    · rw [List.nodup_cons] at hr_nodup; rw [arcPairs_cons_cons, List.mem_cons] at h
      rcases h with hpair | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hab : u ≠ v := fun heq ↦ hr_nodup.1 (heq ▸ List.mem_cons_self)
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hab]
      · obtain ⟨hu_t, hv_t⟩ := mem_of_mem_arcPairs_endpoints hmem
        have hau : a ≠ u := fun heq ↦ hr_nodup.1 (heq ▸ hu_t)
        have hav : a ≠ v := fun heq ↦ hr_nodup.1 (heq ▸ hv_t)
        simp [List.idxOf_cons_ne _ hau, List.idxOf_cons_ne _ hav, ih hr_nodup.2 hmem]

private lemma sum_arcVisits_subset_le {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) {S : Finset (Fin (n + 2))} (hS : S ⊆ customerNodes n) :
    let V_S := (pathInterior r).toFinset.filter fun v ↦ v ∈ S
    (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r) ≤ if V_S.Nonempty then V_S.card - 1 else 0 := by
  classical
  intro V_S
  let E := (S ×ˢ S).filter fun e ↦ e ∈ (arcPairs r).toFinset
  have hsum_eq : (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r) = E.card := by
    calc (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r)
        = ∑ e ∈ S ×ˢ S, if e ∈ (arcPairs r).toFinset then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases he : e ∈ (arcPairs r).toFinset
          · simp [he, (arcVisits_eq_one_iff_of_nodup hr.nodup).mpr (List.mem_toFinset.mp he)]
          · simp [he, arcVisits_eq_zero_iff.mpr fun hmem ↦ he (List.mem_toFinset.mpr hmem)]
      _ = E.card := by simp [E]
  rw [hsum_eq]
  have himg_sub : E.image Prod.fst ⊆ V_S := by
    intro u hu
    obtain ⟨⟨u', v⟩, heE, hu_eq⟩ := Finset.mem_image.mp hu
    dsimp only at hu_eq; subst hu_eq
    rcases Finset.mem_filter.mp heE with ⟨huvS, huvr⟩
    rcases Finset.mem_product.mp huvS with ⟨huS, _⟩
    have hu_mem_r : u' ∈ r := (mem_of_mem_arcPairs_endpoints (List.mem_toFinset.mp huvr)).1
    have hu_int : u' ∈ pathInterior r :=
      (hr.isDepotPath.mem_pathInterior_iff_of_customer (hS huS)).mpr hu_mem_r
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_int, huS⟩
  have hinj : Set.InjOn Prod.fst (E : Set (Fin (n + 2) × Fin (n + 2))) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ∈ arcPairs r := List.mem_toFinset.mp (Finset.mem_filter.mp he₁).2
    have h2 : e₂ ∈ arcPairs r := List.mem_toFinset.mp (Finset.mem_filter.mp he₂).2
    exact Prod.ext heq (arcPairs_unique_out_nodup hr.nodup h1 (heq ▸ h2))
  by_cases hne : V_S.Nonempty
  · simp only [hne, ↓reduceIte]
    have hne_eq : E.image Prod.fst ≠ V_S := by
      intro heq
      obtain ⟨u_prev, hu_prev, hmax⟩ := V_S.exists_max_image (fun v ↦ List.idxOf v r) hne
      obtain ⟨⟨u_e, v⟩, heE, rfl⟩ := Finset.mem_image.mp (heq ▸ hu_prev)
      rcases Finset.mem_filter.mp heE with ⟨huvS, huvr⟩
      rcases Finset.mem_product.mp huvS with ⟨_, hvS⟩
      have hv_mem_r : v ∈ r := (mem_of_mem_arcPairs_endpoints (List.mem_toFinset.mp huvr)).2
      have hv_int : v ∈ pathInterior r :=
        (hr.isDepotPath.mem_pathInterior_iff_of_customer (hS hvS)).mpr hv_mem_r
      have hv_VS : v ∈ V_S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_int, hvS⟩
      have hlt := idxOf_lt_of_mem_arcPairs hr.nodup (List.mem_toFinset.mp huvr)
      have hle : List.idxOf v r ≤ List.idxOf u_e r := hmax v hv_VS
      omega
    have hlt_card : E.card < V_S.card := by
      rw [← Finset.card_image_of_injOn hinj]
      by_contra hge
      exact hne_eq (Finset.eq_of_subset_of_card_le himg_sub (Nat.le_of_not_lt hge))
    omega
  · simp only [hne, ↓reduceIte]
    have hemp : V_S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have himg_emp : E.image Prod.fst = ∅ := Finset.subset_empty.mp (hemp ▸ himg_sub)
    rw [← Finset.card_image_of_injOn hinj, himg_emp, Finset.card_empty]

private lemma sum_demand_subset_le_pathDemand {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    {r : List (Fin (n + 2))} (hr : N.IsRoute r) {S : Finset (Fin (n + 2))} :
    (∑ v ∈ (pathInterior r).toFinset.filter (fun v ↦ v ∈ S), N.demand v) ≤ pathDemand N r := by
  have hnodup_int : (pathInterior r).Nodup :=
    hr.isDepotPath.nodup_iff_interior_nodup.mp hr.nodup
  have hsub : (pathInterior r).toFinset.filter (fun v ↦ v ∈ S) ⊆ (pathInterior r).toFinset :=
    Finset.filter_subset _ _
  have hle1 :
      (∑ v ∈ (pathInterior r).toFinset.filter (fun v ↦ v ∈ S), N.demand v) ≤
        ∑ v ∈ (pathInterior r).toFinset, N.demand v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hN.demand_nonneg v
  have hsum_int :
      (∑ v ∈ (pathInterior r).toFinset, N.demand v) = pathDemand N (pathInterior r) := by
    rw [pathDemand_def, ← List.sum_toFinset _ hnodup_int]
  exact (hle1.trans_eq hsum_int).trans_eq (hr.isDepotPath.pathDemand_eq_interior hN).symm

/-- **Validity of rounded capacity inequalities (`content.tex:486-488`)**: every integer-feasible
solution `lam` of `(eq:model)` satisfies the rounded capacity inequality for every customer subset
`S ⊆ customerNodes n`. -/
theorem ReevrpNetwork.IsSetPartFeasible.satisfiesRoundedCapacityCut {N : ReevrpNetwork n}
    {ng : NgSets n} {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {S : Finset (Fin (n + 2))}
    (hS : S ⊆ customerNodes n) :
    SatisfiesRoundedCapacityCut N hN ng lam S := by
  classical
  let sol := solutionOfSetPartLam N ng hN lam
  have hsol : N.IsReevrpSolution sol.1 sol.2.1 sol.2.2 := solutionOfSetPartLam_isReevrpSolution hlam
  let A := activeNgRoutes N ng hN lam
  let V_S : List (Fin (n + 2)) → Finset (Fin (n + 2)) :=
    fun r ↦ (pathInterior r).toFinset.filter fun v ↦ v ∈ S
  have hactive_term : ∀ r ∈ ngRouteFinset hN ng,
      (∑ k : ExtendedVehicleType, lam r k) = if r ∈ A then 1 else 0 := by
    intro r hr_ng
    rw [sum_extendedVehicleType]
    by_cases ha : r ∈ A
    · simp only [ha, ↓reduceIte]
      rcases setPartFeasible_active_mode_unique hlam ha with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    · simp only [ha, ↓reduceIte]
      have hnon := hlam.isSetPartLPFeasible.nonneg hr_ng
      have he := hnon .ev; have hn := hnon .nonEV; have hc := hnon .conventional
      have hle0 : lam r .ev + lam r .nonEV + lam r .conventional ≤ 0 :=
        not_lt.mp fun hp ↦ ha (mem_activeNgRoutes_iff.mpr ⟨hr_ng, hp⟩)
      linarith
  have hlhs_eq :
      (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) =
        ∑ r ∈ A, (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) := by
    have hswap1 :
        (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) =
          ∑ k : ExtendedVehicleType, ∑ e ∈ S ×ˢ S,
            ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k := Finset.sum_comm
    have hswap2 :
        (∑ k : ExtendedVehicleType, ∑ e ∈ S ×ˢ S,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) =
          ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
            ∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ) * lam r k :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, hswap2, Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hinner : ∀ r ∈ ngRouteFinset hN ng,
        (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType, (arcVisits e.1 e.2 r : ℝ) * lam r k) =
          if r ∈ A then ∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ) else 0 := fun r hr_ng ↦ by
      have hk : ∀ e ∈ S ×ˢ S,
          (∑ k : ExtendedVehicleType, (arcVisits e.1 e.2 r : ℝ) * lam r k) =
            (arcVisits e.1 e.2 r : ℝ) * ∑ k : ExtendedVehicleType, lam r k :=
        fun e _ ↦ (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hk, ← Finset.sum_mul, hactive_term r hr_ng]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (ngRouteFinset hN ng).filter (fun r ↦ r ∈ A) = A := by
      ext r
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hrA
      exact (mem_activeNgRoutes_iff.mp hrA).1
    rw [hfilt]
  have hroute_of_A : ∀ r ∈ A, N.IsRoute r := by
    intro r hr
    let f : Fin A.card := A.equivFin ⟨r, hr⟩
    have hf_eq : sol.2.1 f = r := by
      change (A.equivFin.symm (A.equivFin ⟨r, hr⟩)).1 = r; simp
    rw [← hf_eq]
    exact hsol.isRoute f
  let A_pos := A.filter fun r ↦ (V_S r).Nonempty
  have hcard_part : (∑ r ∈ A, (V_S r).card) = S.card := by
    have hbi : (∑ r ∈ A, (V_S r).card) = ∑ r ∈ A, ∑ v ∈ S, if v ∈ pathInterior r then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [V_S, Finset.card_filter, Finset.sum_ite_mem]
      rw [Finset.inter_comm, ← Finset.sum_ite_mem]
      simp
    rw [hbi, Finset.sum_comm]
    have hcust : ∀ v ∈ S, (∑ r ∈ A, if v ∈ pathInterior r then 1 else 0) = 1 := by
      intro v hv
      have hv_cust : v ∈ customerNodes n := hS hv
      have hsum_nv : (∑ r ∈ A, nodeVisits v r) = 1 := by
        have h1 := hsol.sum_nodeVisits_eq_one hv_cust
        have hbij : (∑ f : Fin sol.1, nodeVisits v (sol.2.1 f)) = ∑ r ∈ A, nodeVisits v r := by
          change (∑ f : Fin A.card, nodeVisits v (A.equivFin.symm f).1) = ∑ r ∈ A, nodeVisits v r
          rw [← Finset.sum_coe_sort A]
          exact Finset.sum_equiv A.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)
        rwa [← hbij]
      have hcongr : ∀ r ∈ A, (if v ∈ pathInterior r then 1 else 0) = nodeVisits v r := by
        intro r hr
        have hr_route := hroute_of_A r hr
        by_cases hmem : v ∈ r
        · have hv_int := (hr_route.isDepotPath.mem_pathInterior_iff_of_customer hv_cust).mpr hmem
          simp [hv_int, (nodeVisits_eq_one_iff_of_nodup hr_route.nodup).mpr hmem]
        · have hv_nint : v ∉ pathInterior r :=
            mt (hr_route.isDepotPath.mem_pathInterior_iff_of_customer hv_cust).mp hmem
          simp [hv_nint, nodeVisits_eq_zero_iff.mpr hmem]
      rw [Finset.sum_congr rfl hcongr, hsum_nv]
    rw [Finset.sum_congr rfl hcust, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_pos : (∑ r ∈ A_pos, (V_S r).card) = S.card := by
    rw [← hcard_part]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hrA hrn ↦ ?_
    have hemp : V_S r = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hrn (Finset.mem_filter.mpr ⟨hrA, hne⟩)
    simp [hemp]
  have hlhs_le :
      (∑ r ∈ A, (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ))) ≤
        (S.card : ℝ) - (A_pos.card : ℝ) := by
    have hnat :
        (∑ r ∈ A, (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r)) ≤
          ∑ r ∈ A, if (V_S r).Nonempty then (V_S r).card - 1 else 0 :=
      Finset.sum_le_sum fun r hr ↦ sum_arcVisits_subset_le (hroute_of_A r hr) hS
    have hrhs_nat :
        (∑ r ∈ A, if (V_S r).Nonempty then (V_S r).card - 1 else 0) =
          ∑ r ∈ A_pos, ((V_S r).card - 1) := by
      rw [← Finset.sum_filter]
    have hcard_sum : A_pos.card = ∑ _r ∈ A_pos, 1 := by simp
    have hsub_nat :
        (∑ r ∈ A_pos, ((V_S r).card - 1)) + A_pos.card = S.card := by
      rw [← hcard_pos, hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have h1 : 1 ≤ (V_S r).card := Finset.one_le_card.mpr (Finset.mem_filter.mp hr).2
      omega
    have hcast :
        ((∑ r ∈ A, (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r) : ℕ) : ℝ) ≤
          (S.card : ℝ) - (A_pos.card : ℝ) := by
      have hle_nat : (∑ r ∈ A, (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r)) + A_pos.card ≤ S.card := by
        omega
      have hcast' :
          ((∑ r ∈ A, (∑ e ∈ S ×ˢ S, arcVisits e.1 e.2 r) : ℕ) : ℝ) + (A_pos.card : ℝ) ≤
            (S.card : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    simpa [Nat.cast_sum] using hcast
  have hdem_sum : (∑ i ∈ S, N.demand i) = ∑ r ∈ A_pos, ∑ v ∈ V_S r, N.demand v := by
    have hbi : (∑ r ∈ A_pos, ∑ v ∈ V_S r, N.demand v) =
        ∑ r ∈ A_pos, ∑ v ∈ S, if v ∈ pathInterior r then N.demand v else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [V_S, Finset.sum_filter, Finset.sum_ite_mem]
      rw [Finset.inter_comm, ← Finset.sum_ite_mem]
      simp
    rw [hbi, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_cust : v ∈ customerNodes n := hS hv
    have hsum_nv : (∑ r ∈ A, nodeVisits v r) = 1 := by
      have h1 := hsol.sum_nodeVisits_eq_one hv_cust
      have hbij : (∑ f : Fin sol.1, nodeVisits v (sol.2.1 f)) = ∑ r ∈ A, nodeVisits v r := by
        change (∑ f : Fin A.card, nodeVisits v (A.equivFin.symm f).1) = ∑ r ∈ A, nodeVisits v r
        rw [← Finset.sum_coe_sort A]
        exact Finset.sum_equiv A.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      rwa [← hbij]
    have hex : ∃ r₀ ∈ A, v ∈ pathInterior r₀ := by
      by_contra hnone; push Not at hnone
      have hzero : (∑ r ∈ A, nodeVisits v r) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ nodeVisits_eq_zero_iff.mpr fun hmem ↦ ?_
        exact hnone r hr (((hroute_of_A r hr).isDepotPath.mem_pathInterior_iff_of_customer
          hv_cust).mpr hmem)
      omega
    obtain ⟨r₀, hr₀A, hv_r₀⟩ := hex
    have hr₀_pos : r₀ ∈ A_pos := Finset.mem_filter.mpr ⟨hr₀A, ⟨v, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hv_r₀, hv⟩⟩⟩
    rw [Finset.sum_eq_single r₀]
    · simp [hv_r₀]
    · intro r hr hne
      have hrA : r ∈ A := (Finset.mem_filter.mp hr).1
      have hnot_int : v ∉ pathInterior r := by
        intro hv_int
        have hv_r : v ∈ r :=
          ((hroute_of_A r hrA).isDepotPath.mem_pathInterior_iff_of_customer hv_cust).mp hv_int
        have hv_r0 : v ∈ r₀ :=
          ((hroute_of_A r₀ hr₀A).isDepotPath.mem_pathInterior_iff_of_customer hv_cust).mp hv_r₀
        have hv0 := (nodeVisits_eq_one_iff_of_nodup (hroute_of_A r₀ hr₀A).nodup).mpr hv_r0
        have hv1 := (nodeVisits_eq_one_iff_of_nodup (hroute_of_A r hrA).nodup).mpr hv_r
        have hpair : nodeVisits v r₀ + nodeVisits v r =
            ∑ r' ∈ ({r₀, r} : Finset (List (Fin (n + 2)))), nodeVisits v r' :=
          (Finset.sum_pair (Ne.symm hne)).symm
        have hle : (∑ r' ∈ ({r₀, r} : Finset (List (Fin (n + 2)))), nodeVisits v r') ≤
            ∑ r' ∈ A, nodeVisits v r' :=
          Finset.sum_le_sum_of_subset fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        omega
      simp [hnot_int]
    · intro hnot; exact (hnot hr₀_pos).elim
  have hdem_le : (∑ i ∈ S, N.demand i) ≤ (A_pos.card : ℝ) * N.capacity := by
    rw [hdem_sum]
    calc (∑ r ∈ A_pos, ∑ v ∈ V_S r, N.demand v)
        ≤ ∑ r ∈ A_pos, N.capacity := Finset.sum_le_sum fun r hr ↦
          (sum_demand_subset_le_pathDemand hN (hroute_of_A r (Finset.mem_filter.mp hr).1)).trans
            (hroute_of_A r (Finset.mem_filter.mp hr).1).demand_le
      _ = (A_pos.card : ℝ) * N.capacity := by rw [Finset.sum_const, nsmul_eq_mul]
  have hceil_le : (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ) ≤ (A_pos.card : ℝ) := by
    exact_mod_cast Int.ceil_le.mpr ((div_le_iff₀ hN.capacity_pos).mpr hdem_le)
  rw [satisfiesRoundedCapacityCut_def, hlhs_eq]
  linarith

/-- Strengthening inequality `(eq:str_ineq)` (`content.tex:490-492`):
`\sum_{r \in \mathcal{R}^{ng}} \delta_r \lambda_{r k_g} \ge
D_E \sum_{r \in \mathcal{R}^{ng}} \lambda_{r k_g}`. -/
@[expose] noncomputable def SatisfiesStrengtheningIneq (N : ReevrpNetwork n) (hN : N.IsWellFormed)
    (ng : NgSets n) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) : Prop :=
  N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV) ≤
    ∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV

/-- Definitional unfolding of `SatisfiesStrengtheningIneq`. -/
lemma satisfiesStrengtheningIneq_def (N : ReevrpNetwork n) (hN : N.IsWellFormed)
    (ng : NgSets n) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) :
    SatisfiesStrengtheningIneq N hN ng lam =
      (N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV) ≤
        ∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV) := rfl

/-- **Validity of strengthening inequality `(eq:str_ineq)` (`content.tex:490-494`)**: every
integer-feasible solution of `(eq:model)` satisfies `(eq:str_ineq)`. -/
theorem ReevrpNetwork.IsSetPartFeasible.satisfiesStrengtheningIneq {N : ReevrpNetwork n}
    {ng : NgSets n} {hN : N.IsWellFormed} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) :
    SatisfiesStrengtheningIneq N hN ng lam := by
  rw [satisfiesStrengtheningIneq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr_ng ↦ ?_
  rcases hlam.binary hr_ng .nonEV with h0 | h1
  · rw [h0, mul_zero, mul_zero]
  · have hrA : r ∈ activeNgRoutes N ng hN lam := by
      refine mem_activeNgRoutes_iff.mpr ⟨hr_ng, ?_⟩
      have he := hlam.isSetPartLPFeasible.nonneg hr_ng .ev
      have hc := hlam.isSetPartLPFeasible.nonneg hr_ng .conventional
      linarith
    have hgt := setPartFeasible_active_nonEV_dist_gt hlam hrA h1
    rw [h1, mul_one, mul_one]
    exact hgt.le

/-- **Strict LP strengthening by `(eq:str_ineq)` (`content.tex:489-495`)**: on
`baselineDemoNetwork`, splitting `demoRoute0` (`15 ≤ 33` miles) half onto `.ev` and half onto
`.nonEV` while assigning `demoRoute1` (`57 > 33` miles) to `.conventional` is LP-feasible for
`(eq:model)` yet strictly violates `(eq:str_ineq)`. -/
theorem baselineDemo_exists_lpFeasible_not_satisfiesStrengtheningIneq :
    ∃ lam : List (Fin 6) → ExtendedVehicleType → ℝ,
      baselineDemoNetwork.IsSetPartLPFeasible demoNgSets baselineDemoNetwork_isWellFormed lam ∧
        ¬ SatisfiesStrengtheningIneq baselineDemoNetwork baselineDemoNetwork_isWellFormed
          demoNgSets lam := by
  classical
  let lam : List (Fin 6) → ExtendedVehicleType → ℝ := fun r k ↦
    if r = demoRoute0 ∧ k = .ev then 1 / 2
    else if r = demoRoute0 ∧ k = .nonEV then 1 / 2
    else if r = demoRoute1 ∧ k = .conventional then 1
    else 0
  have hd0_ng : demoRoute0 ∈ ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets :=
    (mem_ngRouteFinset_iff baselineDemoNetwork_isWellFormed demoNgSets).mpr demoRoute0_isNgRoute
  have hd1_ng : demoRoute1 ∈ ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets :=
    (mem_ngRouteFinset_iff baselineDemoNetwork_isWellFormed demoNgSets).mpr demoRoute1_isNgRoute
  have h01 : demoRoute0 ≠ demoRoute1 := by decide
  have hd0_dist : pathDist baselineDemoNetwork demoRoute0 = 15 := by
    change pathDist baselineDemoNetwork [0, 1, 5] = 15
    simp only [pathDist_cons_cons, pathDist_singleton]
    change (|(0 : ℝ) - 6| + |(0 : ℝ) - 2|) + ((|(6 : ℝ) - 1| + |(2 : ℝ) - 0|) + 0) = 15
    norm_num
  have hsum_k : ∀ k : ExtendedVehicleType,
      (∑ r ∈ ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets, lam r k) =
        lam demoRoute0 k + lam demoRoute1 k := by
    intro k
    have hsub : ({demoRoute0, demoRoute1} : Finset (List (Fin 6))) ⊆
        ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_pair h01
    · intro r _ hr
      have hr0 : r ≠ demoRoute0 := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
      have hr1 : r ≠ demoRoute1 := fun h ↦
        hr (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      simp [lam, hr0, hr1]
  refine ⟨lam, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hsub : ({demoRoute0, demoRoute1} : Finset (List (Fin 6))) ⊆
        ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have h1 : ∀ k : ExtendedVehicleType,
        (∑ r ∈ ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets,
          (nodeVisits i r : ℝ) * lam r k) =
          (nodeVisits i demoRoute0 : ℝ) * lam demoRoute0 k +
            (nodeVisits i demoRoute1 : ℝ) * lam demoRoute1 k := by
      intro k
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_pair h01
      · intro r _ hr
        have hr0 : r ≠ demoRoute0 := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
        have hr1 : r ≠ demoRoute1 := fun h ↦
          hr (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        simp [lam, hr0, hr1]
    have hl0_e : lam demoRoute0 .ev = 1 / 2 := by dsimp only [lam]; simp
    have hl0_n : lam demoRoute0 .nonEV = 1 / 2 := by dsimp only [lam]; simp
    have hl0_c : lam demoRoute0 .conventional = 0 := by dsimp only [lam]; simp [h01]
    have hl1_e : lam demoRoute1 .ev = 0 := by dsimp only [lam]; simp [h01.symm]
    have hl1_n : lam demoRoute1 .nonEV = 0 := by dsimp only [lam]; simp [h01.symm]
    have hl1_c : lam demoRoute1 .conventional = 1 := by dsimp only [lam]; simp
    rw [sum_extendedVehicleType, h1 .ev, h1 .nonEV, h1 .conventional,
      hl0_e, hl0_n, hl0_c, hl1_e, hl1_n, hl1_c]
    have hdeg := baselineDemo_allHybrid_isReevrpSolution.1.sum_nodeVisits_eq_one hi
    rw [Fin.sum_univ_two] at hdeg
    have hdeg_r : (nodeVisits i demoRoute0 : ℝ) + (nodeVisits i demoRoute1 : ℝ) = 1 := by
      exact_mod_cast hdeg
    linarith
  · rw [Finset.sum_add_distrib, hsum_k .ev, hsum_k .nonEV]
    have hl0_e : lam demoRoute0 .ev = 1 / 2 := by dsimp only [lam]; simp
    have hl0_n : lam demoRoute0 .nonEV = 1 / 2 := by dsimp only [lam]; simp
    have hl1_e : lam demoRoute1 .ev = 0 := by dsimp only [lam]; simp [h01.symm]
    have hl1_n : lam demoRoute1 .nonEV = 0 := by dsimp only [lam]; simp [h01.symm]
    rw [hl0_e, hl0_n, hl1_e, hl1_n]
    simp; norm_num
  · rw [hsum_k .conventional]
    have hl0_c : lam demoRoute0 .conventional = 0 := by dsimp only [lam]; simp [h01]
    have hl1_c : lam demoRoute1 .conventional = 1 := by dsimp only [lam]; simp
    rw [hl0_c, hl1_c]
    simp
  · intro p hp _
    have hsub : ({demoRoute0, demoRoute1} : Finset (List (Fin 6))) ⊆
        ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hinner : ∀ e ∈ pathClosureArcs baselineDemoNetwork p,
        (∑ r ∈ ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets,
          (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) =
          (arcVisits e.1 e.2 demoRoute0 : ℝ) * (1 / 2) := by
      intro e _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair h01]
        have hl0_n : lam demoRoute0 .nonEV = 1 / 2 := by dsimp only [lam]; simp
        have hl1_n : lam demoRoute1 .nonEV = 0 := by dsimp only [lam]; simp [h01.symm]
        rw [hl0_n, hl1_n]; ring
      · intro r _ hr
        have hr0 : r ≠ demoRoute0 := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
        have hr1 : r ≠ demoRoute1 := fun h ↦
          hr (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        simp [lam, hr0, hr1]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    have hpos_arcs : (2 : ℝ) ≤ ((arcPairs p).length : ℝ) := by
      have hlen : 2 ≤ (arcPairs p).length := by
        have := length_arcPairs p; have := hp.isDepotPath.length_ge_three; omega
      exact_mod_cast hlen
    have hcount_le :
        (∑ e ∈ pathClosureArcs baselineDemoNetwork p,
          (arcVisits e.1 e.2 demoRoute0 : ℝ)) ≤ 2 := by
      have hsub_tot :
          (∑ e ∈ pathClosureArcs baselineDemoNetwork p, arcVisits e.1 e.2 demoRoute0) ≤
            ∑ i : Fin 6, ∑ j : Fin 6, arcVisits i j demoRoute0 := by
        rw [← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have htot_eq :
          (∑ i : Fin 6, ∑ j : Fin 6, arcVisits i j demoRoute0) = 2 := by
        rw [sum_arcVisits_eq_length_arcPairs]; rfl
      have hcast :
          ((∑ e ∈ pathClosureArcs baselineDemoNetwork p,
            arcVisits e.1 e.2 demoRoute0 : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast hsub_tot.trans_eq htot_eq
      simpa [Nat.cast_sum] using hcast
    have hhalf_le :
        (∑ i ∈ pathClosureArcs baselineDemoNetwork p,
          (arcVisits i.1 i.2 demoRoute0 : ℝ)) * (1 / 2) ≤ 1 := by
      linarith
    linarith
  · intro r _ hgt
    by_cases hr0 : r = demoRoute0
    · subst hr0; change (33 : ℝ) < pathDist baselineDemoNetwork demoRoute0 at hgt; linarith
    · by_cases hr1 : r = demoRoute1
      · subst hr1; simp [lam, h01.symm]
      · simp [lam, hr0, hr1]
  · intro r hr k
    have hr0 : r ≠ demoRoute0 := fun h ↦ hr (h ▸ hd0_ng)
    have hr1 : r ≠ demoRoute1 := fun h ↦ hr (h ▸ hd1_ng)
    simp [lam, hr0, hr1]
  · intro r _ k
    dsimp only [lam]
    split_ifs <;> norm_num
  · rw [satisfiesStrengtheningIneq_def]
    have hsub : ({demoRoute0, demoRoute1} : Finset (List (Fin 6))) ⊆
        ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hsum_d :
        (∑ r ∈ ngRouteFinset baselineDemoNetwork_isWellFormed demoNgSets,
          pathDist baselineDemoNetwork r * lam r .nonEV) =
          pathDist baselineDemoNetwork demoRoute0 * (1 / 2) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair h01]
        have hl0_n : lam demoRoute0 .nonEV = 1 / 2 := by dsimp only [lam]; simp
        have hl1_n : lam demoRoute1 .nonEV = 0 := by dsimp only [lam]; simp [h01.symm]
        rw [hl0_n, hl1_n]; ring
      · intro r _ hr
        have hr0 : r ≠ demoRoute0 := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
        have hr1 : r ≠ demoRoute1 := fun h ↦
          hr (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        simp [lam, hr0, hr1]
    rw [hsum_k .nonEV, hsum_d, hd0_dist]
    have hl0_n : lam demoRoute0 .nonEV = 1 / 2 := by dsimp only [lam]; simp
    have hl1_n : lam demoRoute1 .nonEV = 0 := by dsimp only [lam]; simp [h01.symm]
    rw [hl0_n, hl1_n]
    change ¬ ((33 : ℝ) * (1 / 2 + 0) ≤ 15 * (1 / 2))
    norm_num

end CuttingPlanesAndSeparation

/-! ### Section 4.3.3: Route Enumeration, Branching Variables, and `BranchCut` Tree Bound -/

section BranchingAndEnumeration

variable {n : ℕ}

private lemma exists_nat_sum_nat_mul_binary {α : Type*} (s : Finset α)
    (c : α → ℕ) {f : α → ℝ} (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) :
    ∃ m : ℕ, (∑ x ∈ s, (c x : ℝ) * f x) = (m : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert ha, hm]
    rcases hf a (Finset.mem_insert_self a s) with h0 | h1
    · exact ⟨m, by rw [h0, mul_zero, zero_add]⟩
    · exact ⟨c a + m, by rw [h1, mul_one, Nat.cast_add]⟩

/-- Primary branching variable `\sum_{r \in \mathcal{R}^{ng}} \alpha_{ir} \lambda_{rk}`
assigning customer `i \in \mathcal{V}_C` to extended vehicle type `k \in \mathcal{K}^+`
(`content.tex:504-508`). -/
@[expose] noncomputable def customerModeVar (N : ReevrpNetwork n) (hN : N.IsWellFormed)
    (ng : NgSets n) (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i : Fin (n + 2))
    (k : ExtendedVehicleType) : ℝ :=
  ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k

/-- Definitional unfolding of `customerModeVar`. -/
lemma customerModeVar_def (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i : Fin (n + 2))
    (k : ExtendedVehicleType) :
    customerModeVar N hN ng lam i k =
      ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * lam r k := rfl

/-- Secondary flow branching variable
`\sum_{k \in \mathcal{K}^+} \sum_{r \in \mathcal{R}^{ng}} \beta_{ijr} \lambda_{rk}`
on arc `(i, j)` (`content.tex:509-512`). -/
@[expose] noncomputable def arcFlowVar (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i j : Fin (n + 2)) : ℝ :=
  ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng, (arcVisits i j r : ℝ) * lam r k

/-- Definitional unfolding of `arcFlowVar`. -/
lemma arcFlowVar_def (N : ReevrpNetwork n) (hN : N.IsWellFormed) (ng : NgSets n)
    (lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ) (i j : Fin (n + 2)) :
    arcFlowVar N hN ng lam i j =
      ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng, (arcVisits i j r : ℝ) * lam r k := rfl

/-- Across `k \in \mathcal{K}^+`, `customerModeVar` sums to `1` for every customer node under any
LP-feasible solution. -/
theorem sum_customerModeVar_eq_one {N : ReevrpNetwork n} {hN : N.IsWellFormed} {ng : NgSets n}
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartLPFeasible ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ k : ExtendedVehicleType, customerModeVar N hN ng lam i k) = 1 :=
  hlam.degrees hi

/-- At every IP-feasible solution of `(eq:model)`, each primary customer-mode branching variable
`customerModeVar` takes binary values in `{0, 1}`. -/
theorem customerModeVar_binary_of_isSetPartFeasible {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    {ng : NgSets n} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n)
    (k : ExtendedVehicleType) :
    customerModeVar N hN ng lam i k = 0 ∨ customerModeVar N hN ng lam i k = 1 := by
  have hle_one : customerModeVar N hN ng lam i k ≤ 1 := by
    rw [← sum_customerModeVar_eq_one hlam.isSetPartLPFeasible hi, sum_extendedVehicleType]
    have hnon : ∀ k' : ExtendedVehicleType, 0 ≤ customerModeVar N hN ng lam i k' := fun k' ↦
      Finset.sum_nonneg fun r _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hlam.isSetPartLPFeasible.nonneg_all r k')
    cases k <;> linarith [hnon .ev, hnon .nonEV, hnon .conventional]
  obtain ⟨m, hm⟩ := exists_nat_sum_nat_mul_binary (ngRouteFinset hN ng) (nodeVisits i)
    fun r hr ↦ hlam.binary hr k
  rw [customerModeVar_def, hm] at hle_one ⊢
  have hm_le : m ≤ 1 := by exact_mod_cast hle_one
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl <;> simp

/-- At every IP-feasible solution of `(eq:model)`, each secondary arc-flow branching variable
`arcFlowVar` takes binary values in `{0, 1}` whenever `i ∈ customerNodes n`. -/
theorem arcFlowVar_binary_of_isSetPartFeasible {N : ReevrpNetwork n} {hN : N.IsWellFormed}
    {ng : NgSets n} {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam) {i : Fin (n + 2)} (hi : i ∈ customerNodes n)
    (j : Fin (n + 2)) :
    arcFlowVar N hN ng lam i j = 0 ∨ arcFlowVar N hN ng lam i j = 1 := by
  have hnon_j : ∀ j' : Fin (n + 2), 0 ≤ arcFlowVar N hN ng lam i j' := fun j' ↦
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hlam.isSetPartLPFeasible.nonneg_all r k)
  have hle_out :
      arcFlowVar N hN ng lam i j ≤
        ∑ j' : Fin (n + 2), arcFlowVar N hN ng lam i j' :=
    Finset.single_le_sum (fun j' _ ↦ hnon_j j') (Finset.mem_univ j)
  have hout_eq : (∑ j' : Fin (n + 2), arcFlowVar N hN ng lam i j') = 1 := by
    simp only [arcFlowVar_def]
    rw [Finset.sum_comm]
    have hk : ∀ k : ExtendedVehicleType,
        (∑ j' : Fin (n + 2), ∑ r ∈ ngRouteFinset hN ng, (arcVisits i j' r : ℝ) * lam r k) =
          customerModeVar N hN ng lam i k := by
      intro k
      rw [Finset.sum_comm, customerModeVar_def]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← Finset.sum_mul]
      have hr_ng := (mem_ngRouteFinset_iff hN ng).mp hr
      have hcnt : (∑ j' : Fin (n + 2), (arcVisits i j' r : ℝ)) = (nodeVisits i r : ℝ) := by
        exact_mod_cast hr_ng.isDepotPath.sum_arcVisits_out_eq_nodeVisits hi
      rw [hcnt]
    rw [Finset.sum_congr rfl (fun k _ ↦ hk k),
      sum_customerModeVar_eq_one hlam.isSetPartLPFeasible hi]
  have hle_one : arcFlowVar N hN ng lam i j ≤ 1 := hle_out.trans_eq hout_eq
  obtain ⟨m₁, hm₁⟩ := exists_nat_sum_nat_mul_binary (ngRouteFinset hN ng) (arcVisits i j)
    fun r hr ↦ hlam.binary hr .ev
  obtain ⟨m₂, hm₂⟩ := exists_nat_sum_nat_mul_binary (ngRouteFinset hN ng) (arcVisits i j)
    fun r hr ↦ hlam.binary hr .nonEV
  obtain ⟨m₃, hm₃⟩ := exists_nat_sum_nat_mul_binary (ngRouteFinset hN ng) (arcVisits i j)
    fun r hr ↦ hlam.binary hr .conventional
  have hnat : arcFlowVar N hN ng lam i j = ((m₁ + m₂ + m₃ : ℕ) : ℝ) := by
    rw [arcFlowVar_def, sum_extendedVehicleType, hm₁, hm₂, hm₃, Nat.cast_add, Nat.cast_add]
  rw [hnat] at hle_one ⊢
  have hm_le : m₁ + m₂ + m₃ ≤ 1 := by exact_mod_cast hle_one
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

/-- **Reduced-cost route elimination (`content.tex:501-503`)**: if `d` is dual sign-feasible with
nonnegative reduced costs on all columns (so `bpcDualObj N d` is a valid dual lower bound), and
column `(r, k)` has reduced cost strictly exceeding the primal-dual gap `z_ub - bpcDualObj N d`,
then `lam r k = 0` in every IP-feasible solution `lam` with objective at most `z_ub`. -/
theorem route_inactive_of_reducedCost_gt_gap {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) {d : BpcDuals n} (hd : d.IsDualSignFeasible)
    (hrc_ev : ∀ r ∈ ngRouteFinset hN ng, pathDist N r ≤ N.evRange →
      0 ≤ spprcReducedCost N d r .ev)
    (hrc_nonEV : ∀ r ∈ ngRouteFinset hN ng, 0 ≤ spprcReducedCost N d r .nonEV)
    (hrc_conv : ∀ r ∈ ngRouteFinset hN ng, 0 ≤ spprcReducedCost N d r .conventional)
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartFeasible ng hN lam)
    {zUb : ℝ} (hzUb : setPartCost N ng hN lam ≤ zUb)
    {r₀ : List (Fin (n + 2))} (hr₀ : r₀ ∈ ngRouteFinset hN ng) {k₀ : ExtendedVehicleType}
    (hgap : zUb - bpcDualObj N d < spprcReducedCost N d r₀ k₀) :
    lam r₀ k₀ = 0 := by
  rcases hlam.binary hr₀ k₀ with h0 | h1
  · exact h0
  · exfalso
    have hrcc : ∀ S ∈ (customerNodes n).powerset,
        (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
          ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) ≤
          (S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ) := fun S hS ↦
      hlam.satisfiesRoundedCapacityCut (Finset.mem_powerset.mp hS)
    have hwd := bpcDualObj_add_sum_reducedCost_le_setPartCost hN ng hd
      hlam.isSetPartLPFeasible hrcc hlam.satisfiesStrengtheningIneq
    have hrc_nonneg_all : ∀ r ∈ ngRouteFinset hN ng, ∀ k : ExtendedVehicleType,
        0 ≤ spprcReducedCost N d r k * lam r k := by
      intro r hr k
      cases k with
      | ev =>
        by_cases hgt : N.evRange < pathDist N r
        · rw [hlam.ev_eq_zero hr hgt, mul_zero]
        · exact mul_nonneg (hrc_ev r hr (not_lt.mp hgt)) (hlam.isSetPartLPFeasible.nonneg hr .ev)
      | nonEV =>
        exact mul_nonneg (hrc_nonEV r hr) (hlam.isSetPartLPFeasible.nonneg hr .nonEV)
      | conventional =>
        exact mul_nonneg (hrc_conv r hr) (hlam.isSetPartLPFeasible.nonneg hr .conventional)
    have hsingle : spprcReducedCost N d r₀ k₀ ≤
        ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          spprcReducedCost N d r k * lam r k := by
      have h1' : spprcReducedCost N d r₀ k₀ * lam r₀ k₀ ≤
          ∑ k : ExtendedVehicleType, spprcReducedCost N d r₀ k * lam r₀ k :=
        Finset.single_le_sum (fun k _ ↦ hrc_nonneg_all r₀ hr₀ k) (Finset.mem_univ k₀)
      have h2' : (∑ k : ExtendedVehicleType, spprcReducedCost N d r₀ k * lam r₀ k) ≤
          ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
            spprcReducedCost N d r k * lam r k :=
        Finset.single_le_sum
          (fun r hr ↦ Finset.sum_nonneg fun k _ ↦ hrc_nonneg_all r hr k) hr₀
      rw [h1, mul_one] at h1'
      exact h1'.trans h2'
    linarith

/-- **Primary branching tree size bound (`content.tex:504-508`)**: branching on the `3n` binary
customer-to-vehicle-type assignment variables `customerNodes n × ExtendedVehicleType` via
`branchCutTree` produces at most `2 * 2 ^ (3 * n) - 1` search-tree nodes. -/
theorem bpcPrimaryBranchTree_nodeCount_le (n : ℕ)
    (cut : Set (customerNodes n × ExtendedVehicleType → ℝ) →
      Set (customerNodes n × ExtendedVehicleType → ℝ))
    (w : customerNodes n × ExtendedVehicleType → ℝ)
    (P : Set (customerNodes n × ExtendedVehicleType → ℝ)) :
    (branchCutTree cut w P (0 : customerNodes n × ExtendedVehicleType → ℤ)
      (fun _ ↦ (1 : ℤ))).nodeCount ≤ 2 * 2 ^ (3 * n) - 1 := by
  have hle : (0 : customerNodes n × ExtendedVehicleType → ℤ) ≤ fun _ ↦ (1 : ℤ) :=
    fun _ ↦ zero_le_one
  have hbound := branchCutTree_nodeCount_le_prod cut w P hle
  have hcard : Fintype.card (customerNodes n × ExtendedVehicleType) = 3 * n := by
    rw [Fintype.card_prod, Fintype.card_coe, card_customerNodes, card_extendedVehicleType,
      Nat.mul_comm]
  have hprod :
      (∏ _i : customerNodes n × ExtendedVehicleType, ((1 : ℤ) - (0 : ℤ) + 1).toNat) =
        2 ^ (3 * n) := by
    rw [Finset.prod_const, Finset.card_univ, hcard]
    rfl
  exact hbound.trans_eq (congrArg (fun x ↦ 2 * x - 1) hprod)

end BranchingAndEnumeration

end Papers.arxiv_2112_12769
