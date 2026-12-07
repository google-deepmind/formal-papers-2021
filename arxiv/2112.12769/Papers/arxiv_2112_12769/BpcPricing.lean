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

public import Papers.arxiv_2112_12769.SetPartitioningEquiv

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch-Price-and-Cut SPPRC Pricing Subproblems and Dominance Rules

Formalization of Section 4.3.1 (`content.tex:434-463, 495, 502-503`) of Subramanyam, Cokyasar,
Larson, and Stinson, *Joint Routing of Conventional and Range-Extended Electric Vehicles in a
Large Metropolitan Network* (`arXiv:2112.12769v2`, `content.tex`):

- **SPPRC pricing arc costs, dual variables, and Lagrangian dual bounds**:
  arc travel costs `spprcBaseArcCost` for `k ∈ {.ev, .nonEV, .conventional}`, master LP and cut
  dual multipliers `BpcDuals`, modified arc reduced costs `spprcReducedArcCost` proving that
  `(eq:degrees)`, fleet-size bounds, IPECs `(eq:ipec)`, rounded capacity cuts, and `(eq:str_ineq)`
  are robust cuts modifying only arc costs, and the pricing dual lower bound
  `bpcDualObj_add_fleet_bound_le_setPartCost`.
- **Disposable vs. weak dominance in labeling dynamic programming**:
  `spprc_disposable_dominance` and `spprc_disposable_dominance_ev` for disposable resources
  `(F_p, η_p, τ_p)` (and `δ_p` for `.ev`), `spprc_weak_dominance_nonEV` requiring `δ_p = δ_{p'}`
  under the lower distance threshold `D_E < δ_r` for `.nonEV`, and
  `spprc_disposable_dominance_nonEV_counterexample` proving that strict inequality `δ_p < δ_{p'}`
  fails under the nondisposable lower distance bound.

## Main declarations

- **SPPRC pricing & dual bounds**: `spprcBaseArcCost`, `sum_spprcBaseArcCost_eq_setPartRouteCost`,
  `BpcDuals`, `BpcDuals.IsDualSignFeasible`, `shortRoutesFinset`, `spprcReducedArcCost`,
  `spprcReducedCost`, `sum_spprcReducedArcCost_eq_spprcReducedCost`, `bpcDualObj`,
  `bpcDualObj_add_sum_reducedCost_le_setPartCost`, `bpcDualObj_add_fleet_bound_le_setPartCost`,
  `bpcDualObj_le_setPartCost_of_nonneg_reducedCost`.
- **SPPRC dominance**: `IsPartialDepotPath`, `spprc_disposable_dominance`,
  `spprc_disposable_dominance_ev`, `spprc_weak_dominance_nonEV`,
  `spprc_disposable_dominance_nonEV_counterexample`.

## Source correspondence

- `content.tex`:
  - Section 4.3.1 (lines 434–463): SPPRC arc costs, dual modifications, disposable vs. weak
    dominance.
  - Section 4.3.2 (line 495): robustness of IPECs, rounded capacity cuts, and `\label{eq:str_ineq}`.
  - Section 4.3.3 (lines 502–503): dual bound from exact SPPRC pricing.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12769

/-! ### Depot-endpoint and path-concatenation helpers -/

section DepotEndpointHelpers

variable {n : ℕ}

private lemma nodeVisits_originDepot_eq_one {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : nodeVisits (originDepot n) p = 1 := by
  have horig_not_mid : originDepot n ∉ pathInterior p :=
    fun h ↦ originDepot_not_mem_customerNodes n (hp.mem_pathInterior h)
  conv_lhs => rw [hp.eq_cons_append_singleton]
  rw [nodeVisits_cons, nodeVisits_append, nodeVisits_cons, nodeVisits_nil, nodeVisits_def]
  simp [List.count_eq_zero.mpr horig_not_mid]

private lemma sum_arcVisits_originDepot_out_eq_one {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : (∑ j : Fin (n + 2), arcVisits (originDepot n) j p) = 1 := by
  have hlast : p.getLast? ≠ some (originDepot n) := by
    rw [hp.getLast_eq]; simp
  have h := sum_arcVisits_out_add_getLast p hp.ne_nil (originDepot n)
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlast), add_zero,
    nodeVisits_originDepot_eq_one hp] at h
  exact h

private lemma pathDist_eq_sum_arcPairs (N : ReevrpNetwork n) :
    ∀ (p : List (Fin (n + 2))), pathDist N p = ((arcPairs p).map fun e ↦ N.dist e.1 e.2).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [pathDist_cons_cons, arcPairs_cons_cons, List.map_cons, List.sum_cons,
      pathDist_eq_sum_arcPairs N (b :: t)]

private lemma pathDist_append_of_getLast {N : ReevrpNetwork n} {p ext : List (Fin (n + 2))}
    (hp : p ≠ []) (hext : ext ≠ []) :
    pathDist N (p ++ ext) =
      pathDist N p + N.dist (p.getLast hp) (ext.head hext) + pathDist N ext := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rcases ext with _ | ⟨c, t2⟩
      · exact (hext rfl).elim
      · simp [pathDist_cons_cons, pathDist_singleton]
    · have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hcons : (a :: b :: t') ++ ext = a :: ((b :: t') ++ ext) := rfl
      have hcons2 : (b :: t') ++ ext = b :: (t' ++ ext) := rfl
      rw [hcons, hcons2, pathDist_cons_cons, ← hcons2, ih ht, pathDist_cons_cons,
        List.getLast_cons ht]
      ring

private lemma pathDemand_append_eq (N : ReevrpNetwork n) (p ext : List (Fin (n + 2))) :
    pathDemand N (p ++ ext) = pathDemand N p + pathDemand N ext := by
  simp [pathDemand_def]

private lemma pathDuration_append_of_getLast {N : ReevrpNetwork n} {p ext : List (Fin (n + 2))}
    (hp : p ≠ []) (hext : ext ≠ []) :
    pathDuration N (p ++ ext) =
      pathDuration N p + (N.travelTime (p.getLast hp) (ext.head hext) +
        N.serviceTime (p.getLast hp)) + pathDuration N ext := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rcases ext with _ | ⟨c, t2⟩
      · exact (hext rfl).elim
      · simp [pathDuration_cons_cons, pathDuration_singleton]
    · have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hcons : (a :: b :: t') ++ ext = a :: ((b :: t') ++ ext) := rfl
      have hcons2 : (b :: t') ++ ext = b :: (t' ++ ext) := rfl
      rw [hcons, hcons2, pathDuration_cons_cons, ← hcons2, ih ht, pathDuration_cons_cons,
        List.getLast_cons ht]
      ring

end DepotEndpointHelpers

/-! ### Section 4.3.1: SPPRC Pricing Arc Costs, Dual Variables & Reduced-Cost Decomposition -/

section SpprcPricing

variable {n : ℕ}

/-- Base SPPRC arc travel cost (`content.tex:440-442`) on arc `(i, j)` for extended vehicle
type `k`: `c_e d_{ij}` for `.ev`, `c_0 d_{ij}` for `.conventional`, and
`c_g d_{ij} - \mathbb{I}[i = 0](c_g - c_e) D_E` for `.nonEV`. -/
@[expose] def spprcBaseArcCost (N : ReevrpNetwork n) (k : ExtendedVehicleType)
    (i j : Fin (n + 2)) : ℝ :=
  match k with
  | .ev => N.costEV * N.dist i j
  | .nonEV => N.costNonEV * N.dist i j -
      (if i = originDepot n then (N.costNonEV - N.costEV) * N.evRange else 0)
  | .conventional => N.costCV * N.dist i j

/-- Definitional unfolding of `spprcBaseArcCost`. -/
lemma spprcBaseArcCost_def (N : ReevrpNetwork n) (k : ExtendedVehicleType)
    (i j : Fin (n + 2)) :
    spprcBaseArcCost N k i j = match k with
      | .ev => N.costEV * N.dist i j
      | .nonEV => N.costNonEV * N.dist i j -
          (if i = originDepot n then (N.costNonEV - N.costEV) * N.evRange else 0)
      | .conventional => N.costCV * N.dist i j := rfl

@[simp, grind =] theorem spprcBaseArcCost_ev (N : ReevrpNetwork n) (i j : Fin (n + 2)) :
    spprcBaseArcCost N .ev i j = N.costEV * N.dist i j := rfl

@[simp, grind =] theorem spprcBaseArcCost_nonEV (N : ReevrpNetwork n) (i j : Fin (n + 2)) :
    spprcBaseArcCost N .nonEV i j = N.costNonEV * N.dist i j -
      (if i = originDepot n then (N.costNonEV - N.costEV) * N.evRange else 0) := rfl

@[simp, grind =] theorem spprcBaseArcCost_conventional (N : ReevrpNetwork n)
    (i j : Fin (n + 2)) :
    spprcBaseArcCost N .conventional i j = N.costCV * N.dist i j := rfl

/-- Summing `spprcBaseArcCost` over all arcs of any depot path `p` reproduces the exact
set-partitioning column cost `setPartRouteCost N p k`. -/
theorem sum_spprcBaseArcCost_eq_setPartRouteCost {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (k : ExtendedVehicleType) :
    ((arcPairs p).map fun e ↦ spprcBaseArcCost N k e.1 e.2).sum = setPartRouteCost N p k := by
  rw [sum_arcPairs_eq_sum_arcVisits]
  simp only [nsmul_eq_mul]
  have hdist_sum :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j p : ℝ) * N.dist i j) =
        pathDist N p := by
    rw [pathDist_eq_sum_arcPairs, sum_arcPairs_eq_sum_arcVisits]
    simp only [nsmul_eq_mul]
  cases k with
  | ev =>
    simp only [spprcBaseArcCost_ev, setPartRouteCost_ev]
    calc (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j p : ℝ) * (N.costEV * N.dist i j))
        = N.costEV * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j p : ℝ) * N.dist i j := by
          simp_rw [← mul_assoc, mul_comm _ N.costEV, mul_assoc, ← Finset.mul_sum]
      _ = N.costEV * pathDist N p := by rw [hdist_sum]
  | conventional =>
    simp only [spprcBaseArcCost_conventional, setPartRouteCost_conventional]
    calc (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j p : ℝ) * (N.costCV * N.dist i j))
        = N.costCV * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j p : ℝ) * N.dist i j := by
          simp_rw [← mul_assoc, mul_comm _ N.costCV, mul_assoc, ← Finset.mul_sum]
      _ = N.costCV * pathDist N p := by rw [hdist_sum]
  | nonEV =>
    simp only [spprcBaseArcCost_nonEV, setPartRouteCost_nonEV, mul_sub, Finset.sum_sub_distrib]
    have h1 :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          (arcVisits i j p : ℝ) * (N.costNonEV * N.dist i j)) =
          N.costNonEV * pathDist N p := by
      calc (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
              (arcVisits i j p : ℝ) * (N.costNonEV * N.dist i j))
          = N.costNonEV * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
              (arcVisits i j p : ℝ) * N.dist i j := by
            simp_rw [← mul_assoc, mul_comm _ N.costNonEV, mul_assoc, ← Finset.mul_sum]
        _ = N.costNonEV * pathDist N p := by rw [hdist_sum]
    have horig_cast :
        (∑ j : Fin (n + 2), (arcVisits (originDepot n) j p : ℝ)) = 1 := by
      exact_mod_cast sum_arcVisits_originDepot_out_eq_one hp
    have h2 :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          (arcVisits i j p : ℝ) *
            if i = originDepot n then (N.costNonEV - N.costEV) * N.evRange else 0) =
          (N.costNonEV - N.costEV) * N.evRange := by
      have hinner : ∀ i : Fin (n + 2),
          (∑ j : Fin (n + 2), (arcVisits i j p : ℝ) *
            if i = originDepot n then (N.costNonEV - N.costEV) * N.evRange else 0) =
            if i = originDepot n then
              (∑ j : Fin (n + 2), (arcVisits (originDepot n) j p : ℝ)) *
                ((N.costNonEV - N.costEV) * N.evRange)
            else 0 := fun i ↦ by
        by_cases hi : i = originDepot n
        · subst hi; simp [Finset.sum_mul]
        · simp [hi]
      simp_rw [hinner]
      simp [horig_cast]
    rw [h1, h2]

/-- Dual multipliers of the restricted master LP `(eq:model)` plus active IPEC, rounded capacity,
and strengthening cuts (`content.tex:443, 495`). -/
@[ext] structure BpcDuals (n : ℕ) where
  /-- Dual variables `\pi_i` for degree constraints `(eq:degrees)` (`0` at depot nodes). -/
  degDual : Fin (n + 2) → ℝ
  /-- Dual variable `\mu_h \le 0` for the hybrid fleet-size bound `(eq:fleet-size-hybrid)`. -/
  hybridFleetDual : ℝ
  /-- Dual variable `\mu_c \le 0` for the CV fleet-size bound `(eq:fleet-size-conventional)`. -/
  convFleetDual : ℝ
  /-- Dual variables `\gamma_p \le 0` for active IPECs `(eq:ipec)`. -/
  ipecDual : List (Fin (n + 2)) → ℝ
  /-- Dual variables `\sigma_S \le 0` for active rounded capacity cuts. -/
  rccDual : Finset (Fin (n + 2)) → ℝ
  /-- Dual variable `\xi \ge 0` for the strengthening inequality `(eq:str_ineq)`. -/
  strDual : ℝ

/-- Dual sign-feasibility for the minimization master LP (`\le` constraints carry nonpositive
duals, `\ge` strengthening inequality carries a nonnegative dual, and depot degree duals vanish). -/
def BpcDuals.IsDualSignFeasible (d : BpcDuals n) : Prop :=
  d.degDual (originDepot n) = 0 ∧ d.degDual (destDepot n) = 0 ∧
    d.hybridFleetDual ≤ 0 ∧ d.convFleetDual ≤ 0 ∧
    (∀ p, d.ipecDual p ≤ 0) ∧ (∀ S, d.rccDual S ≤ 0) ∧ 0 ≤ d.strDual

@[simp, grind =] theorem BpcDuals.isDualSignFeasible_iff {d : BpcDuals n} :
    d.IsDualSignFeasible ↔
      d.degDual (originDepot n) = 0 ∧ d.degDual (destDepot n) = 0 ∧
        d.hybridFleetDual ≤ 0 ∧ d.convFleetDual ≤ 0 ∧
        (∀ p, d.ipecDual p ≤ 0) ∧ (∀ S, d.rccDual S ≤ 0) ∧ 0 ≤ d.strDual := Iff.rfl

/-- Active short elementary routes `p \in \mathcal{R}` with `pathDist N p \le N.evRange` indexing
the IPECs `(eq:ipec)`. -/
@[expose] noncomputable def shortRoutesFinset (N : ReevrpNetwork n) :
    Finset (List (Fin (n + 2))) := by
  classical
  exact (routeFinset N).filter fun p ↦ pathDist N p ≤ N.evRange

/-- Definitional unfolding of `shortRoutesFinset`. -/
lemma shortRoutesFinset_def (N : ReevrpNetwork n) :
    shortRoutesFinset N = by
      classical
      exact (routeFinset N).filter fun p ↦ pathDist N p ≤ N.evRange := rfl

@[simp, grind =] theorem mem_shortRoutesFinset_iff {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} :
    p ∈ shortRoutesFinset N ↔ N.IsRoute p ∧ pathDist N p ≤ N.evRange := by
  classical
  rw [shortRoutesFinset_def, Finset.mem_filter, mem_routeFinset_iff]

/-- SPPRC reduced arc cost `\bar{c}_{ij}^{(k)}` incorporating all master LP and robust-cut duals
onto arc `(i, j)` (`content.tex:443, 495`). -/
@[expose] noncomputable def spprcReducedArcCost (N : ReevrpNetwork n)
    (d : BpcDuals n) (k : ExtendedVehicleType) (i j : Fin (n + 2)) : ℝ := by
  classical
  exact spprcBaseArcCost N k i j - d.degDual j -
    (if i = originDepot n then
      match k with
      | .ev => d.hybridFleetDual
      | .nonEV => d.hybridFleetDual
      | .conventional => d.convFleetDual
    else 0) -
    (match k with
     | .nonEV =>
       ∑ p ∈ shortRoutesFinset N, if (i, j) ∈ pathClosureArcs N p then d.ipecDual p else 0
     | _ => 0) -
    (∑ S ∈ (customerNodes n).powerset, if i ∈ S ∧ j ∈ S then d.rccDual S else 0) -
    (match k with
     | .nonEV => d.strDual * (N.dist i j - if i = originDepot n then N.evRange else 0)
     | _ => 0)

/-- Definitional unfolding of `spprcReducedArcCost`. -/
lemma spprcReducedArcCost_def (N : ReevrpNetwork n)
    (d : BpcDuals n) (k : ExtendedVehicleType) (i j : Fin (n + 2)) :
    spprcReducedArcCost N d k i j = by
      classical
      exact spprcBaseArcCost N k i j - d.degDual j -
        (if i = originDepot n then
          match k with
          | .ev => d.hybridFleetDual
          | .nonEV => d.hybridFleetDual
          | .conventional => d.convFleetDual
        else 0) -
        (match k with
         | .nonEV =>
           ∑ p ∈ shortRoutesFinset N, if (i, j) ∈ pathClosureArcs N p then d.ipecDual p else 0
         | _ => 0) -
        (∑ S ∈ (customerNodes n).powerset, if i ∈ S ∧ j ∈ S then d.rccDual S else 0) -
        (match k with
         | .nonEV => d.strDual * (N.dist i j - if i = originDepot n then N.evRange else 0)
         | _ => 0) := rfl

/-- Column reduced cost `\bar{c}_{rk}` of route `r` and extended vehicle type `k` in the
restricted master LP (`content.tex:437, 495`). -/
@[expose] noncomputable def spprcReducedCost (N : ReevrpNetwork n)
    (d : BpcDuals n) (r : List (Fin (n + 2))) (k : ExtendedVehicleType) : ℝ :=
  setPartRouteCost N r k -
    (∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i) -
    (match k with
     | .ev => d.hybridFleetDual
     | .nonEV => d.hybridFleetDual
     | .conventional => d.convFleetDual) -
    (match k with
     | .nonEV => ∑ p ∈ shortRoutesFinset N,
         (∑ e ∈ pathClosureArcs N p, (arcVisits e.1 e.2 r : ℝ)) * d.ipecDual p
     | _ => 0) -
    (∑ S ∈ (customerNodes n).powerset,
      (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S) -
    (match k with
     | .nonEV => d.strDual * (pathDist N r - N.evRange)
     | _ => 0)

/-- Definitional unfolding of `spprcReducedCost`. -/
lemma spprcReducedCost_def (N : ReevrpNetwork n)
    (d : BpcDuals n) (r : List (Fin (n + 2))) (k : ExtendedVehicleType) :
    spprcReducedCost N d r k =
      setPartRouteCost N r k -
        (∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i) -
        (match k with
         | .ev => d.hybridFleetDual
         | .nonEV => d.hybridFleetDual
         | .conventional => d.convFleetDual) -
        (match k with
         | .nonEV => ∑ p ∈ shortRoutesFinset N,
             (∑ e ∈ pathClosureArcs N p, (arcVisits e.1 e.2 r : ℝ)) * d.ipecDual p
         | _ => 0) -
        (∑ S ∈ (customerNodes n).powerset,
          (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S) -
        (match k with
         | .nonEV => d.strDual * (pathDist N r - N.evRange)
         | _ => 0) := rfl

/-- **Robustness of BPC cuts (`content.tex:495`)**: for every depot path `r` and every vehicle
subtype `k`, summing `spprcReducedArcCost` along `arcPairs r` equals the exact LP column reduced
cost `spprcReducedCost N d r k`. -/
theorem sum_spprcReducedArcCost_eq_spprcReducedCost {N : ReevrpNetwork n}
    {d : BpcDuals n} (hd : d.IsDualSignFeasible) {r : List (Fin (n + 2))} (hr : N.IsDepotPath r)
    (k : ExtendedVehicleType) :
    ((arcPairs r).map fun e ↦ spprcReducedArcCost N d k e.1 e.2).sum =
      spprcReducedCost N d r k := by
  classical
  have hbase := sum_spprcBaseArcCost_eq_setPartRouteCost hr k
  rw [sum_arcPairs_eq_sum_arcVisits] at hbase ⊢
  simp only [nsmul_eq_mul] at hbase ⊢
  simp only [spprcReducedArcCost_def, spprcReducedCost_def, mul_sub, Finset.sum_sub_distrib]
  have hdeg :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j r : ℝ) * d.degDual j) =
        ∑ j ∈ customerNodes n, (nodeVisits j r : ℝ) * d.degDual j := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (n + 2),
        (∑ i : Fin (n + 2), (arcVisits i j r : ℝ) * d.degDual j) =
          if j ∈ customerNodes n then (nodeVisits j r : ℝ) * d.degDual j else 0 := fun j ↦ by
      rw [← Finset.sum_mul]
      by_cases hj : j ∈ customerNodes n
      · simp only [hj, ↓reduceIte]
        have hcnt : (∑ i : Fin (n + 2), (arcVisits i j r : ℝ)) = (nodeVisits j r : ℝ) := by
          exact_mod_cast hr.sum_arcVisits_in_eq_nodeVisits hj
        rw [hcnt]
      · simp only [hj, ↓reduceIte]
        rcases not_and_or.mp (mt mem_customerNodes_iff.mpr hj) with h0 | hdest
        · rw [not_ne_iff.mp h0, hd.1, mul_zero]
        · rw [not_ne_iff.mp hdest, hd.2.1, mul_zero]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
  have horig_cast : (∑ j : Fin (n + 2), (arcVisits (originDepot n) j r : ℝ)) = 1 := by
    exact_mod_cast sum_arcVisits_originDepot_out_eq_one hr
  have hfleet : ∀ (μ : ℝ),
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        (arcVisits i j r : ℝ) * if i = originDepot n then μ else 0) = μ := fun μ ↦ by
    have hinner : ∀ i : Fin (n + 2),
        (∑ j : Fin (n + 2), (arcVisits i j r : ℝ) * if i = originDepot n then μ else 0) =
          if i = originDepot n then
            (∑ j : Fin (n + 2), (arcVisits (originDepot n) j r : ℝ)) * μ
          else 0 := fun i ↦ by
      by_cases hi : i = originDepot n
      · subst hi; simp [Finset.sum_mul]
      · simp [hi]
    simp_rw [hinner]; simp [horig_cast]
  have hrcc :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        (arcVisits i j r : ℝ) *
          ∑ S ∈ (customerNodes n).powerset, if i ∈ S ∧ j ∈ S then d.rccDual S else 0) =
        ∑ S ∈ (customerNodes n).powerset,
          (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S := by
    have hswap1 :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          (arcVisits i j r : ℝ) *
            ∑ S ∈ (customerNodes n).powerset, if i ∈ S ∧ j ∈ S then d.rccDual S else 0) =
          ∑ i : Fin (n + 2), ∑ S ∈ (customerNodes n).powerset, ∑ j : Fin (n + 2),
            (arcVisits i j r : ℝ) * if i ∈ S ∧ j ∈ S then d.rccDual S else 0 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product_right (s := Finset.univ) (t := Finset.univ)
      (f := fun e : Fin (n + 2) × Fin (n + 2) ↦
        (arcVisits e.1 e.2 r : ℝ) * if e.1 ∈ S ∧ e.2 ∈ S then d.rccDual S else 0)]
    rw [← Finset.sum_subset (s₁ := S ×ˢ S) (s₂ := Finset.univ ×ˢ Finset.univ)
      (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : e.1 ∈ S ∧ e.2 ∈ S := Finset.mem_product.mp he
      simp [he']
    · intro e _ he
      have he' : ¬ (e.1 ∈ S ∧ e.2 ∈ S) := fun h ↦ he (Finset.mem_product.mpr h)
      simp [he']
  have hipec :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        (arcVisits i j r : ℝ) *
          ∑ p ∈ shortRoutesFinset N, if (i, j) ∈ pathClosureArcs N p then d.ipecDual p else 0) =
        ∑ p ∈ shortRoutesFinset N,
          (∑ e ∈ pathClosureArcs N p, (arcVisits e.1 e.2 r : ℝ)) * d.ipecDual p := by
    have hswap1 :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          (arcVisits i j r : ℝ) *
            ∑ p ∈ shortRoutesFinset N, if (i, j) ∈ pathClosureArcs N p then d.ipecDual p else 0) =
          ∑ i : Fin (n + 2), ∑ p ∈ shortRoutesFinset N, ∑ j : Fin (n + 2),
            (arcVisits i j r : ℝ) * if (i, j) ∈ pathClosureArcs N p then d.ipecDual p else 0 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product_right (s := Finset.univ) (t := Finset.univ)
      (f := fun e : Fin (n + 2) × Fin (n + 2) ↦
        (arcVisits e.1 e.2 r : ℝ) * if (e.1, e.2) ∈ pathClosureArcs N p then d.ipecDual p else 0)]
    rw [← Finset.sum_subset (s₁ := pathClosureArcs N p) (s₂ := Finset.univ ×ˢ Finset.univ)
      (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [he]
    · intro e _ he; simp [he]
  have hstr :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        (arcVisits i j r : ℝ) *
          (d.strDual * N.dist i j - d.strDual * if i = originDepot n then N.evRange else 0)) =
        d.strDual * pathDist N r - d.strDual * N.evRange := by
    have hdist_sum :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (arcVisits i j r : ℝ) * N.dist i j) =
          pathDist N r := by
      rw [pathDist_eq_sum_arcPairs, sum_arcPairs_eq_sum_arcVisits]; simp only [nsmul_eq_mul]
    have hde_sum :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          (arcVisits i j r : ℝ) * if i = originDepot n then N.evRange else 0) = N.evRange :=
      hfleet N.evRange
    have hterm_rw : ∀ i j : Fin (n + 2),
        (arcVisits i j r : ℝ) *
          (d.strDual * N.dist i j - d.strDual * if i = originDepot n then N.evRange else 0) =
          d.strDual * ((arcVisits i j r : ℝ) * N.dist i j) -
            d.strDual * ((arcVisits i j r : ℝ) * if i = originDepot n then N.evRange else 0) :=
      fun _ _ ↦ by ring
    simp_rw [hterm_rw, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hdist_sum, hde_sum]
  cases k with
  | ev =>
    rw [hbase, hdeg, hfleet d.hybridFleetDual, hrcc]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  | conventional =>
    rw [hbase, hdeg, hfleet d.convFleetDual, hrcc]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  | nonEV =>
    rw [hbase, hdeg, hfleet d.hybridFleetDual, hipec, hrcc, hstr]

/-- Dual objective value associated with `BpcDuals` for `(eq:model)` plus active cuts. -/
noncomputable def bpcDualObj (N : ReevrpNetwork n) (d : BpcDuals n) : ℝ :=
  (∑ i ∈ customerNodes n, d.degDual i) +
    (N.fleetAvail .hybrid : ℝ) * d.hybridFleetDual +
    (N.fleetAvail .conventional : ℝ) * d.convFleetDual +
    (∑ p ∈ shortRoutesFinset N, (((arcPairs p).length : ℝ) - 1) * d.ipecDual p) +
    (∑ S ∈ (customerNodes n).powerset,
      ((S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ)) * d.rccDual S)

/-- Core LP weak-duality inequality: `bpcDualObj` plus the column-weighted sum of reduced costs
never exceeds the primal objective `setPartCost`. -/
theorem bpcDualObj_add_sum_reducedCost_le_setPartCost {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) {d : BpcDuals n} (hd : d.IsDualSignFeasible)
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartLPFeasible ng hN lam)
    (hrcc : ∀ S ∈ (customerNodes n).powerset,
      (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) ≤
        (S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ))
    (hstr : N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV) ≤
      ∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV) :
    bpcDualObj N d +
      (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
        spprcReducedCost N d r k * lam r k) ≤ setPartCost N ng hN lam := by
  classical
  have hrc_sum :
      (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
        spprcReducedCost N d r k * lam r k) =
        setPartCost N ng hN lam -
          (∑ i ∈ customerNodes n, d.degDual i) -
          (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) * d.hybridFleetDual -
          (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) * d.convFleetDual -
          (∑ p ∈ shortRoutesFinset N,
            (∑ e ∈ pathClosureArcs N p,
              ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) *
              d.ipecDual p) -
          (∑ S ∈ (customerNodes n).powerset,
            (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
              ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) *
              d.rccDual S) -
          d.strDual * ((∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV) -
            N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV)) := by
    have hgoal :
        (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          spprcReducedCost N d r k * lam r k) =
          (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType, setPartRouteCost N r k * lam r k) -
            (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
              (∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i) * lam r k) -
            (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
              (match k with
               | .ev => d.hybridFleetDual
               | .nonEV => d.hybridFleetDual
               | .conventional => d.convFleetDual) * lam r k) -
            (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
              (match k with
               | .nonEV => ∑ p ∈ shortRoutesFinset N,
                   (∑ e ∈ pathClosureArcs N p, (arcVisits e.1 e.2 r : ℝ)) * d.ipecDual p
               | _ => 0) * lam r k) -
            (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
              (∑ S ∈ (customerNodes n).powerset,
                (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S) * lam r k) -
            (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
              (match k with
               | .nonEV => d.strDual * (pathDist N r - N.evRange)
               | _ => 0) * lam r k) := by
      simp only [spprcReducedCost_def, sub_mul, Finset.sum_sub_distrib]
      rfl
    have hdeg_s :
        (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          (∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i) * lam r k) =
          ∑ i ∈ customerNodes n, d.degDual i := by
      have hswap1 :
          (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
            (∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i) * lam r k) =
            ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
              ∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i * lam r k := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      have hswap2 :
          (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
            ∑ i ∈ customerNodes n, (nodeVisits i r : ℝ) * d.degDual i * lam r k) =
            ∑ k : ExtendedVehicleType, ∑ i ∈ customerNodes n,
              ∑ r ∈ ngRouteFinset hN ng, (nodeVisits i r : ℝ) * d.degDual i * lam r k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap1, hswap2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfactor :
          (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
            (nodeVisits i r : ℝ) * d.degDual i * lam r k) =
            (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
              (nodeVisits i r : ℝ) * lam r k) * d.degDual i := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, hlam.degrees hi, one_mul]
    have hfl_s :
        (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          (match k with
           | .ev => d.hybridFleetDual
           | .nonEV => d.hybridFleetDual
           | .conventional => d.convFleetDual) * lam r k) =
          (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) * d.hybridFleetDual +
            (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) * d.convFleetDual := by
      simp only [sum_extendedVehicleType, Finset.sum_add_distrib, Finset.sum_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hipec_s :
        (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          (match k with
           | .nonEV => ∑ p ∈ shortRoutesFinset N,
               (∑ e ∈ pathClosureArcs N p, (arcVisits e.1 e.2 r : ℝ)) * d.ipecDual p
           | _ => 0) * lam r k) =
          ∑ p ∈ shortRoutesFinset N,
            (∑ e ∈ pathClosureArcs N p,
              ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) *
              d.ipecDual p := by
      simp only [sum_extendedVehicleType, zero_mul, zero_add, add_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hrcc_s :
        (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          (∑ S ∈ (customerNodes n).powerset,
            (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S) * lam r k) =
          ∑ S ∈ (customerNodes n).powerset,
            (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
              ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) *
              d.rccDual S := by
      have hswap1 :
          (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
            (∑ S ∈ (customerNodes n).powerset,
              (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S) * lam r k) =
            ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
              ∑ S ∈ (customerNodes n).powerset,
                (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S * lam r k := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      have hswap2 :
          (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
            ∑ S ∈ (customerNodes n).powerset,
              (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S * lam r k) =
            ∑ k : ExtendedVehicleType, ∑ S ∈ (customerNodes n).powerset,
              ∑ r ∈ ngRouteFinset hN ng,
                (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S * lam r k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap1, hswap2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hswap3 :
          (∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
            (∑ e ∈ S ×ˢ S, (arcVisits e.1 e.2 r : ℝ)) * d.rccDual S * lam r k) =
            ∑ k : ExtendedVehicleType, ∑ e ∈ S ×ˢ S, ∑ r ∈ ngRouteFinset hN ng,
              (arcVisits e.1 e.2 r : ℝ) * d.rccDual S * lam r k := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hswap4 :
          (∑ k : ExtendedVehicleType, ∑ e ∈ S ×ˢ S, ∑ r ∈ ngRouteFinset hN ng,
            (arcVisits e.1 e.2 r : ℝ) * d.rccDual S * lam r k) =
            ∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType, ∑ r ∈ ngRouteFinset hN ng,
              (arcVisits e.1 e.2 r : ℝ) * d.rccDual S * lam r k := Finset.sum_comm
      rw [hswap3, hswap4, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hstr_s :
        (∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          (match k with
           | .nonEV => d.strDual * (pathDist N r - N.evRange)
           | _ => 0) * lam r k) =
          d.strDual * ((∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV) -
            N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV)) := by
      simp only [sum_extendedVehicleType, zero_mul, zero_add, add_zero, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hgoal, hdeg_s, hfl_s, hipec_s, hrcc_s, hstr_s, setPartCost_def]; ring
  have h1 :
      (N.fleetAvail .hybrid : ℝ) * d.hybridFleetDual ≤
        (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) * d.hybridFleetDual := by
    rw [mul_comm _ d.hybridFleetDual, mul_comm _ d.hybridFleetDual]
    exact mul_le_mul_of_nonpos_left hlam.fleet_hybrid_le hd.2.2.1
  have h2 :
      (N.fleetAvail .conventional : ℝ) * d.convFleetDual ≤
        (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) * d.convFleetDual := by
    rw [mul_comm _ d.convFleetDual, mul_comm _ d.convFleetDual]
    exact mul_le_mul_of_nonpos_left hlam.fleet_conventional_le hd.2.2.2.1
  have h3 :
      (∑ p ∈ shortRoutesFinset N, (((arcPairs p).length : ℝ) - 1) * d.ipecDual p) ≤
        ∑ p ∈ shortRoutesFinset N,
          (∑ e ∈ pathClosureArcs N p,
            ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV) *
            d.ipecDual p := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp_route, hp_dist⟩ := mem_shortRoutesFinset_iff.mp hp
    rw [mul_comm _ (d.ipecDual p), mul_comm _ (d.ipecDual p)]
    exact mul_le_mul_of_nonpos_left (hlam.ipec hp_route hp_dist) (hd.2.2.2.2.1 p)
  have h4 :
      (∑ S ∈ (customerNodes n).powerset,
        ((S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ)) * d.rccDual S) ≤
        ∑ S ∈ (customerNodes n).powerset,
          (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
            ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) *
            d.rccDual S := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [mul_comm _ (d.rccDual S), mul_comm _ (d.rccDual S)]
    exact mul_le_mul_of_nonpos_left (hrcc S hS) (hd.2.2.2.2.2.1 S)
  have h5 :
      0 ≤ d.strDual * ((∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV) -
        N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV)) :=
    mul_nonneg hd.2.2.2.2.2.2 (sub_nonneg.mpr hstr)
  simp only [bpcDualObj]
  rw [hrc_sum]
  linarith

/-- **Pricing Lagrangian dual lower bound (`content.tex:502-503`)**: if `L_h \le 0` lower-bounds
the reduced costs of all active `.ev` and `.nonEV` columns and `L_c \le 0` lower-bounds the
reduced costs of all `.conventional` columns, then
`bpcDualObj N d + m_{k_h} L_h + m_{k_c} L_c` is a valid lower bound on the primal objective
of every LP-feasible solution satisfying the active cuts. -/
theorem bpcDualObj_add_fleet_bound_le_setPartCost {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) {d : BpcDuals n} (hd : d.IsDualSignFeasible)
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartLPFeasible ng hN lam)
    (hrcc : ∀ S ∈ (customerNodes n).powerset,
      (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) ≤
        (S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ))
    (hstr : N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV) ≤
      ∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV)
    {L_h L_c : ℝ} (hLh_nonpos : L_h ≤ 0) (hLc_nonpos : L_c ≤ 0)
    (hLh_ev : ∀ r ∈ ngRouteFinset hN ng, pathDist N r ≤ N.evRange →
      L_h ≤ spprcReducedCost N d r .ev)
    (hLh_nonEV : ∀ r ∈ ngRouteFinset hN ng, L_h ≤ spprcReducedCost N d r .nonEV)
    (hLc : ∀ r ∈ ngRouteFinset hN ng, L_c ≤ spprcReducedCost N d r .conventional) :
    bpcDualObj N d + (N.fleetAvail .hybrid : ℝ) * L_h +
      (N.fleetAvail .conventional : ℝ) * L_c ≤ setPartCost N ng hN lam := by
  have hwd := bpcDualObj_add_sum_reducedCost_le_setPartCost hN ng hd hlam hrcc hstr
  have hrc_lb :
      (N.fleetAvail .hybrid : ℝ) * L_h + (N.fleetAvail .conventional : ℝ) * L_c ≤
        ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
          spprcReducedCost N d r k * lam r k := by
    have hterm : ∀ r ∈ ngRouteFinset hN ng,
        L_h * (lam r .ev + lam r .nonEV) + L_c * lam r .conventional ≤
          ∑ k : ExtendedVehicleType, spprcReducedCost N d r k * lam r k := by
      intro r hr
      rw [sum_extendedVehicleType]
      have hev : L_h * lam r .ev ≤ spprcReducedCost N d r .ev * lam r .ev := by
        by_cases hgt : N.evRange < pathDist N r
        · rw [hlam.ev_eq_zero hr hgt, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hLh_ev r hr (not_lt.mp hgt)) (hlam.nonneg hr .ev)
      have hnon : L_h * lam r .nonEV ≤ spprcReducedCost N d r .nonEV * lam r .nonEV :=
        mul_le_mul_of_nonneg_right (hLh_nonEV r hr) (hlam.nonneg hr .nonEV)
      have hconv : L_c * lam r .conventional ≤
          spprcReducedCost N d r .conventional * lam r .conventional :=
        mul_le_mul_of_nonneg_right (hLc r hr) (hlam.nonneg hr .conventional)
      linarith
    have hsum1 :
        L_h * (∑ r ∈ ngRouteFinset hN ng, (lam r .ev + lam r .nonEV)) +
          L_c * (∑ r ∈ ngRouteFinset hN ng, lam r .conventional) ≤
          ∑ r ∈ ngRouteFinset hN ng, ∑ k : ExtendedVehicleType,
            spprcReducedCost N d r k * lam r k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    have hfl1 := mul_le_mul_of_nonpos_left hlam.fleet_hybrid_le hLh_nonpos
    have hfl2 := mul_le_mul_of_nonpos_left hlam.fleet_conventional_le hLc_nonpos
    linarith
  linarith

/-- **LP optimality certificate**: when every active column has nonnegative reduced cost,
`bpcDualObj N d` directly lower-bounds `setPartCost N ng hN lam`. -/
theorem bpcDualObj_le_setPartCost_of_nonneg_reducedCost {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    (ng : NgSets n) {d : BpcDuals n} (hd : d.IsDualSignFeasible)
    {lam : List (Fin (n + 2)) → ExtendedVehicleType → ℝ}
    (hlam : N.IsSetPartLPFeasible ng hN lam)
    (hrcc : ∀ S ∈ (customerNodes n).powerset,
      (∑ e ∈ S ×ˢ S, ∑ k : ExtendedVehicleType,
        ∑ r ∈ ngRouteFinset hN ng, (arcVisits e.1 e.2 r : ℝ) * lam r k) ≤
        (S.card : ℝ) - (⌈(∑ i ∈ S, N.demand i) / N.capacity⌉ : ℝ))
    (hstr : N.evRange * (∑ r ∈ ngRouteFinset hN ng, lam r .nonEV) ≤
      ∑ r ∈ ngRouteFinset hN ng, pathDist N r * lam r .nonEV)
    (hrc_ev : ∀ r ∈ ngRouteFinset hN ng, pathDist N r ≤ N.evRange →
      0 ≤ spprcReducedCost N d r .ev)
    (hrc_nonEV : ∀ r ∈ ngRouteFinset hN ng, 0 ≤ spprcReducedCost N d r .nonEV)
    (hrc_conv : ∀ r ∈ ngRouteFinset hN ng, 0 ≤ spprcReducedCost N d r .conventional) :
    bpcDualObj N d ≤ setPartCost N ng hN lam := by
  have h := bpcDualObj_add_fleet_bound_le_setPartCost hN ng hd hlam hrcc hstr
    (L_h := 0) (L_c := 0) le_rfl le_rfl hrc_ev hrc_nonEV hrc_conv
  linarith

end SpprcPricing

/-! ### Section 4.3.1: Disposable vs. Weak Dominance in Labeling DP -/

section SpprcDominance

variable {n : ℕ}

/-- Partial depot path starting at `originDepot n`, having at least one customer vertex, traversing
only customer nodes in `p.tail`, and forming a directed chain in `N.graph` (`content.tex:452`). -/
def IsPartialDepotPath (N : ReevrpNetwork n) (p : List (Fin (n + 2))) : Prop :=
  2 ≤ p.length ∧ p.head? = some (originDepot n) ∧
    (∀ v ∈ p.tail, v ∈ customerNodes n) ∧ p.IsChain N.graph.Adj

@[simp, grind =] theorem isPartialDepotPath_iff {N : ReevrpNetwork n} {p : List (Fin (n + 2))} :
    IsPartialDepotPath N p ↔
      2 ≤ p.length ∧ p.head? = some (originDepot n) ∧
        (∀ v ∈ p.tail, v ∈ customerNodes n) ∧ p.IsChain N.graph.Adj := Iff.rfl

private lemma isPartialDepotPath_ne_nil {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : IsPartialDepotPath N p) : p ≠ [] := by
  intro h; have := hp.1; simp [h] at this

private lemma pathInterior_append_singleton_of_partial {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} (hp : IsPartialDepotPath N p) (b : Fin (n + 2)) :
    pathInterior (p ++ [b]) = p.tail := by
  rcases p with _ | ⟨a, _ | ⟨c, t⟩⟩
  · exact absurd rfl (isPartialDepotPath_ne_nil hp)
  · have := hp.1; simp at this
  · rw [List.cons_append, List.cons_append, pathInterior_def, List.tail_cons,
      ← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil b [])]
    simp

private lemma ext_ne_nil_of_partial_depotPath {N : ReevrpNetwork n} {p ext : List (Fin (n + 2))}
    (hp : IsPartialDepotPath N p) (hdp : N.IsDepotPath (p ++ ext)) : ext ≠ [] := by
  intro hnil
  rw [hnil, List.append_nil] at hdp
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl (isPartialDepotPath_ne_nil hp)
  · have := hp.1; simp at this
  · have hne : (a :: b :: t) ≠ [] := List.cons_ne_nil a (b :: t)
    have hlast : (a :: b :: t).getLast hne = destDepot n := Option.some.inj
      ((List.getLast?_eq_some_getLast hne).symm.trans hdp.getLast_eq)
    have hmem : destDepot n ∈ b :: t := by
      rw [← hlast, List.getLast_cons (List.cons_ne_nil b t)]
      exact List.getLast_mem (List.cons_ne_nil b t)
    exact destDepot_not_mem_customerNodes n (hp.2.2.1 _ hmem)

private lemma pathInterior_append_of_partial {N : ReevrpNetwork n} {p ext : List (Fin (n + 2))}
    (hp : IsPartialDepotPath N p) (hdp : N.IsDepotPath (p ++ ext)) :
    pathInterior (p ++ ext) = p.tail ++ ext.dropLast := by
  have hext : ext ≠ [] := ext_ne_nil_of_partial_depotPath hp hdp
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl (isPartialDepotPath_ne_nil hp)
  · have := hp.1; simp at this
  · rw [List.cons_append, List.cons_append, pathInterior_def, List.tail_cons,
      ← List.cons_append, List.dropLast_append_of_ne_nil hext]
    rfl

private lemma arcPairs_append_of_ne_nil :
    ∀ {p ext : List (Fin (n + 2))} (hp : p ≠ []) (hext : ext ≠ []),
      arcPairs (p ++ ext) = arcPairs p ++ (p.getLast hp, ext.head hext) :: arcPairs ext
  | [], _, hp, _ => (hp rfl).elim
  | [_], ext, _, hext => by
    rcases ext with _ | ⟨c, t2⟩
    · exact (hext rfl).elim
    · simp [arcPairs_cons_cons]
  | a :: b :: t, ext, _, hext => by
    have ht : b :: t ≠ [] := List.cons_ne_nil b t
    have hcons : (a :: b :: t) ++ ext = a :: ((b :: t) ++ ext) := rfl
    have hcons2 : (b :: t) ++ ext = b :: (t ++ ext) := rfl
    rw [hcons, hcons2, arcPairs_cons_cons, ← hcons2, arcPairs_append_of_ne_nil ht hext,
      arcPairs_cons_cons, List.getLast_cons ht, List.cons_append]

private lemma partialDepotPath_getLast_eq_and_ext_ne {N : ReevrpNetwork n}
    {p₁ p₂ ext : List (Fin (n + 2))} (hp₁ : IsPartialDepotPath N p₁)
    (hp₂ : IsPartialDepotPath N p₂) (hterm : p₁.getLast? = p₂.getLast?)
    (hext : N.IsDepotPath (p₂ ++ ext)) :
    ∃ (hp₁_ne : p₁ ≠ []) (hp₂_ne : p₂ ≠ []),
      p₁.getLast hp₁_ne = p₂.getLast hp₂_ne ∧ ext ≠ [] := by
  have hp₁_ne : p₁ ≠ [] := isPartialDepotPath_ne_nil hp₁
  have hp₂_ne : p₂ ≠ [] := isPartialDepotPath_ne_nil hp₂
  have hlast_eq : p₁.getLast hp₁_ne = p₂.getLast hp₂_ne := Option.some.inj <|
    (List.getLast?_eq_some_getLast hp₁_ne).symm.trans
      (hterm.trans (List.getLast?_eq_some_getLast hp₂_ne))
  exact ⟨hp₁_ne, hp₂_ne, hlast_eq, ext_ne_nil_of_partial_depotPath hp₂ hext⟩

/-- **SPPRC disposable-resource dominance (`content.tex:451-453`)**: if partial depot paths
`p₁` and `p₂` end at the same terminal vertex, `p₁` satisfies `(C1')` up to its terminal vertex
(`IsNgElementary ng (p₁ ++ [destDepot n])`), `F_{p₁} ⊆ F_{p₂}`, `η_{p₁} ≤ η_{p₂}`,
`τ_{p₁} ≤ τ_{p₂}`, and `p₁` has smaller or equal additive arc cost under `w`, then for every
feasible `ng`-route extension `ext` of `p₂`, `p₁ ++ ext` is also a feasible `ng`-route with
smaller or equal total arc cost. -/
theorem spprc_disposable_dominance {N : ReevrpNetwork n} {ng : NgSets n}
    (w : Fin (n + 2) → Fin (n + 2) → ℝ) {p₁ p₂ ext : List (Fin (n + 2))}
    (hp₁ : IsPartialDepotPath N p₁) (hp₂ : IsPartialDepotPath N p₂)
    (hterm : p₁.getLast? = p₂.getLast?)
    (hng₁ : IsNgElementary ng (p₁ ++ [destDepot n]))
    (hF : ngForbidden ng p₁.tail ⊆ ngForbidden ng p₂.tail)
    (hdem : pathDemand N p₁ ≤ pathDemand N p₂)
    (hdur : pathDuration N p₁ ≤ pathDuration N p₂)
    (hcost : ((arcPairs p₁).map fun e ↦ w e.1 e.2).sum ≤
      ((arcPairs p₂).map fun e ↦ w e.1 e.2).sum)
    (hext : N.IsNgRoute ng (p₂ ++ ext)) :
    N.IsNgRoute ng (p₁ ++ ext) ∧
      ((arcPairs (p₁ ++ ext)).map fun e ↦ w e.1 e.2).sum ≤
        ((arcPairs (p₂ ++ ext)).map fun e ↦ w e.1 e.2).sum := by
  obtain ⟨hp₁_ne, hp₂_ne, hlast_eq, hext_ne⟩ :=
    partialDepotPath_getLast_eq_and_ext_ne hp₁ hp₂ hterm hext.isDepotPath
  have hhead_p₁ : (p₁ ++ ext).head? = some (originDepot n) := by
    rw [List.head?_append_of_ne_nil _ hp₁_ne, hp₁.2.1]
  have hlast_p₁ : (p₁ ++ ext).getLast? = some (destDepot n) := by
    rw [List.getLast?_append_of_ne_nil _ hext_ne]
    simpa [List.getLast?_append_of_ne_nil _ hext_ne] using hext.isDepotPath.getLast_eq
  have hlen_p₁ : 3 ≤ (p₁ ++ ext).length := by
    have := hp₁.1; have : 1 ≤ ext.length := List.length_pos_of_ne_nil hext_ne
    rw [List.length_append]; omega
  have hchain_split := List.isChain_append.mp hext.isDepotPath.isChain
  have hchain_p₁ : (p₁ ++ ext).IsChain N.graph.Adj := List.isChain_append.mpr
    ⟨hp₁.2.2.2, hchain_split.2.1, fun x hx y hy ↦ by
      have hx' : x = p₁.getLast hp₁_ne :=
        Option.some.inj ((Option.mem_def.mp hx).symm.trans (List.getLast?_eq_some_getLast hp₁_ne))
      have hy' : y = ext.head hext_ne :=
        Option.some.inj ((Option.mem_def.mp hy).symm.trans (List.head?_eq_some_head hext_ne))
      subst hx'; subst hy'; rw [hlast_eq]
      exact hchain_split.2.2 (p₂.getLast hp₂_ne)
        (Option.mem_def.mpr (List.getLast?_eq_some_getLast hp₂_ne))
        (ext.head hext_ne) (Option.mem_def.mpr (List.head?_eq_some_head hext_ne))⟩
  have hdp₁ : N.IsDepotPath (p₁ ++ ext) := by
    refine ⟨hlen_p₁, hhead_p₁, hlast_p₁, fun v hv ↦ ?_, hchain_p₁⟩
    rcases p₁ with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd rfl hp₁_ne
    · have := hp₁.1; simp at this
    · rw [List.cons_append, pathInterior_def, List.tail_cons,
        List.dropLast_append_of_ne_nil hext_ne, List.mem_append, List.mem_cons] at hv
      rcases hv with (hv_eq | hv1) | hv2
      · exact hv_eq ▸ hp₁.2.2.1 b List.mem_cons_self
      · exact hp₁.2.2.1 v (List.mem_cons_of_mem b hv1)
      · exact hext.isDepotPath.mem_pathInterior (by
          rw [pathInterior_append_of_partial hp₂ hext.isDepotPath]
          exact List.mem_append_right _ hv2)
  have hng₁_tail : ∀ (j : ℕ) (hj : j < p₁.tail.length),
      p₁.tail[j] ∉ ngForbidden ng (p₁.tail.take j) := by
    have hpre := isNgElementary_iff_forall_ngForbidden.mp hng₁
    rw [pathInterior_append_singleton_of_partial hp₁ (destDepot n)] at hpre
    exact hpre
  have hng₂_tail : ∀ (j : ℕ) (hj : j < (p₂.tail ++ ext.dropLast).length),
      (p₂.tail ++ ext.dropLast)[j] ∉ ngForbidden ng ((p₂.tail ++ ext.dropLast).take j) := by
    have hpre := isNgElementary_iff_forall_ngForbidden.mp hext.isNgElementary
    rw [pathInterior_append_of_partial hp₂ hext.isDepotPath] at hpre
    exact hpre
  have hng_p₁_ext : IsNgElementary ng (p₁ ++ ext) := by
    rw [isNgElementary_iff_forall_ngForbidden, pathInterior_append_of_partial hp₁ hdp₁]
    exact isNgElementary_append_of_ngForbidden_subset hng₁_tail hng₂_tail hF
  have hdem₁ : pathDemand N (p₁ ++ ext) ≤ N.capacity := by
    rw [pathDemand_append_eq]
    have hdem₂ := hext.demand_le
    rw [pathDemand_append_eq] at hdem₂
    linarith
  have hdur₁ : pathDuration N (p₁ ++ ext) ≤ N.maxWorkTime := by
    rw [pathDuration_append_of_getLast hp₁_ne hext_ne, hlast_eq]
    have hdur₂ := hext.duration_le
    rw [pathDuration_append_of_getLast hp₂_ne hext_ne] at hdur₂
    linarith
  have hcost₁ :
      ((arcPairs (p₁ ++ ext)).map fun e ↦ w e.1 e.2).sum ≤
        ((arcPairs (p₂ ++ ext)).map fun e ↦ w e.1 e.2).sum := by
    rw [arcPairs_append_of_ne_nil hp₁_ne hext_ne, arcPairs_append_of_ne_nil hp₂_ne hext_ne,
      List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hlast_eq]
    linarith
  exact ⟨⟨hdp₁, hng_p₁_ext, hdem₁, hdur₁⟩, hcost₁⟩

/-- **SPPRC disposable dominance for subtype `.ev` (`content.tex:448, 453`)**: adding the
disposable travel-distance condition `pathDist N p₁ ≤ pathDist N p₂` preserves the EV range
upper bound `pathDist N (p₁ ++ ext) ≤ N.evRange`. -/
theorem spprc_disposable_dominance_ev {N : ReevrpNetwork n} {ng : NgSets n}
    (w : Fin (n + 2) → Fin (n + 2) → ℝ) {p₁ p₂ ext : List (Fin (n + 2))}
    (hp₁ : IsPartialDepotPath N p₁) (hp₂ : IsPartialDepotPath N p₂)
    (hterm : p₁.getLast? = p₂.getLast?)
    (hng₁ : IsNgElementary ng (p₁ ++ [destDepot n]))
    (hF : ngForbidden ng p₁.tail ⊆ ngForbidden ng p₂.tail)
    (hdem : pathDemand N p₁ ≤ pathDemand N p₂)
    (hdur : pathDuration N p₁ ≤ pathDuration N p₂)
    (hdist : pathDist N p₁ ≤ pathDist N p₂)
    (hcost : ((arcPairs p₁).map fun e ↦ w e.1 e.2).sum ≤
      ((arcPairs p₂).map fun e ↦ w e.1 e.2).sum)
    (hext : N.IsNgRoute ng (p₂ ++ ext))
    (hext_ev : pathDist N (p₂ ++ ext) ≤ N.evRange) :
    N.IsNgRoute ng (p₁ ++ ext) ∧ pathDist N (p₁ ++ ext) ≤ N.evRange ∧
      ((arcPairs (p₁ ++ ext)).map fun e ↦ w e.1 e.2).sum ≤
        ((arcPairs (p₂ ++ ext)).map fun e ↦ w e.1 e.2).sum := by
  obtain ⟨hroute, hcost_le⟩ :=
    spprc_disposable_dominance w hp₁ hp₂ hterm hng₁ hF hdem hdur hcost hext
  obtain ⟨hp₁_ne, hp₂_ne, hlast_eq, hext_ne⟩ :=
    partialDepotPath_getLast_eq_and_ext_ne hp₁ hp₂ hterm hext.isDepotPath
  have hdist₁ : pathDist N (p₁ ++ ext) ≤ N.evRange := by
    rw [pathDist_append_of_getLast hp₁_ne hext_ne, hlast_eq]
    rw [pathDist_append_of_getLast hp₂_ne hext_ne] at hext_ev
    linarith
  exact ⟨hroute, hdist₁, hcost_le⟩

/-- **SPPRC weak dominance for nondisposable lower distance bound (`content.tex:455-457`)**:
when `pathDist N p₁ = pathDist N p₂`, dominance preserves `N.evRange < pathDist N (p₁ ++ ext)`. -/
theorem spprc_weak_dominance_nonEV {N : ReevrpNetwork n} {ng : NgSets n}
    (w : Fin (n + 2) → Fin (n + 2) → ℝ) {p₁ p₂ ext : List (Fin (n + 2))}
    (hp₁ : IsPartialDepotPath N p₁) (hp₂ : IsPartialDepotPath N p₂)
    (hterm : p₁.getLast? = p₂.getLast?)
    (hng₁ : IsNgElementary ng (p₁ ++ [destDepot n]))
    (hF : ngForbidden ng p₁.tail ⊆ ngForbidden ng p₂.tail)
    (hdem : pathDemand N p₁ ≤ pathDemand N p₂)
    (hdur : pathDuration N p₁ ≤ pathDuration N p₂)
    (hdist_eq : pathDist N p₁ = pathDist N p₂)
    (hcost : ((arcPairs p₁).map fun e ↦ w e.1 e.2).sum ≤
      ((arcPairs p₂).map fun e ↦ w e.1 e.2).sum)
    (hext : N.IsNgRoute ng (p₂ ++ ext))
    (hext_gt : N.evRange < pathDist N (p₂ ++ ext)) :
    N.IsNgRoute ng (p₁ ++ ext) ∧ N.evRange < pathDist N (p₁ ++ ext) ∧
      ((arcPairs (p₁ ++ ext)).map fun e ↦ w e.1 e.2).sum ≤
        ((arcPairs (p₂ ++ ext)).map fun e ↦ w e.1 e.2).sum := by
  obtain ⟨hroute, hcost_le⟩ :=
    spprc_disposable_dominance w hp₁ hp₂ hterm hng₁ hF hdem hdur hcost hext
  obtain ⟨hp₁_ne, hp₂_ne, hlast_eq, hext_ne⟩ :=
    partialDepotPath_getLast_eq_and_ext_ne hp₁ hp₂ hterm hext.isDepotPath
  have hdist_eq_ext : pathDist N (p₁ ++ ext) = pathDist N (p₂ ++ ext) := by
    rw [pathDist_append_of_getLast hp₁_ne hext_ne, pathDist_append_of_getLast hp₂_ne hext_ne,
      hlast_eq, hdist_eq]
  exact ⟨hroute, hdist_eq_ext ▸ hext_gt, hcost_le⟩

/-- **Counterexample to disposable dominance under lower distance limit (`content.tex:455-458`)**:
there exist a well-formed network `N`, `ng`-sets `ng`, two partial depot paths `p₁, p₂` ending at
the same node with identical forbidden sets, demands, durations, and
`pathDist N p₁ < pathDist N p₂`, and an extension `ext` such that `p₂ ++ ext` satisfies
`N.evRange < pathDist N (p₂ ++ ext)` while `p₁ ++ ext` violates it
(`pathDist N (p₁ ++ ext) ≤ N.evRange`). -/
theorem spprc_disposable_dominance_nonEV_counterexample :
    ∃ (N : ReevrpNetwork 4) (ng : NgSets 4) (p₁ p₂ ext : List (Fin 6)),
      N.IsWellFormed ∧ IsPartialDepotPath N p₁ ∧ IsPartialDepotPath N p₂ ∧
        p₁.getLast? = p₂.getLast? ∧
        ngForbidden ng p₁.tail = ngForbidden ng p₂.tail ∧
        pathDemand N p₁ = pathDemand N p₂ ∧
        pathDuration N p₁ = pathDuration N p₂ ∧
        pathDist N p₁ < pathDist N p₂ ∧
        N.IsNgRoute ng (p₂ ++ ext) ∧
        N.evRange < pathDist N (p₂ ++ ext) ∧
        pathDist N (p₁ ++ ext) ≤ N.evRange := by
  let N : ReevrpNetwork 4 :=
    { graph := completeReevrpGraph 4
      demand := fun i ↦ if i = 0 ∨ i = 5 then 0 else 1
      serviceTime := fun _ ↦ 0
      travelTime := fun _ _ ↦ 1
      dist := fun i j ↦ if i = 0 ∧ j = 2 then 4 else 1
      fleetAvail := fun _ ↦ 2
      capacity := 10
      maxWorkTime := 10
      evRange := 5
      costEV := 1
      costNonEV := 2
      costCV := 3 }
  refine ⟨N, ngSetsSingleton 4, [0, 1, 3], [0, 2, 3], [4, 5],
    ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨completeReevrpGraph_isLoopless 4, by decide, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro i hi
      have h0 : i ≠ 0 := by simpa [originDepot_def] using (mem_customerNodes_iff.mp hi).1
      have h5 : i ≠ 5 := by simpa [destDepot_def, Fin.last] using (mem_customerNodes_iff.mp hi).2
      change (if i = 0 ∨ i = 5 then (0 : ℝ) else 1) > 0
      simp [h0, h5]
    · change (if (originDepot 4) = 0 ∨ (originDepot 4) = 5 then (0 : ℝ) else 1) = 0
      simp [originDepot_def]
    · change (if (destDepot 4) = 0 ∨ (destDepot 4) = 5 then (0 : ℝ) else 1) = 0
      simp [destDepot_def, Fin.last]
    · intro _; change (0 : ℝ) ≤ 0; norm_num
    · intro i j _
      refine ⟨by change (0 : ℝ) < 1; norm_num, ?_⟩
      change (0 : ℝ) < if i = 0 ∧ j = 2 then 4 else 1
      split_ifs <;> norm_num
    · change (0 : ℝ) < 10; norm_num
    · change (0 : ℝ) < 10; norm_num
    · change (0 : ℝ) ≤ 5; norm_num
    · change (1 : ℝ) < 2; norm_num
    · change (2 : ℝ) ≤ 3; norm_num
  · refine ⟨by decide, rfl, ?_,
      .cons_cons (by decide) (.cons_cons (by decide) (.singleton 3))⟩
    intro v hv; revert v hv; decide
  · refine ⟨by decide, rfl, ?_,
      .cons_cons (by decide) (.cons_cons (by decide) (.singleton 3))⟩
    intro v hv; revert v hv; decide
  · have h1 : ngForbidden (ngSetsSingleton 4) ([0, 1, 3] : List (Fin 6)).tail = {3} :=
      ngForbidden_ngSetsSingleton_eq (by decide) (fun v hv ↦ by revert v hv; decide)
    have h2 : ngForbidden (ngSetsSingleton 4) ([0, 2, 3] : List (Fin 6)).tail = {3} :=
      ngForbidden_ngSetsSingleton_eq (by decide) (fun v hv ↦ by revert v hv; decide)
    rw [h1, h2]
  · change pathDemand N [0, 1, 3] = pathDemand N [0, 2, 3]
    simp only [pathDemand_cons, pathDemand_nil]
    norm_num [N]
  · change pathDuration N [0, 1, 3] = pathDuration N [0, 2, 3]
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    norm_num [N]
  · change pathDist N [0, 1, 3] < pathDist N [0, 2, 3]
    simp only [pathDist_cons_cons, pathDist_singleton]
    norm_num [N]
  · refine ⟨⟨by decide, rfl, rfl, fun v hv ↦ by revert v hv; decide,
        .cons_cons (by decide) (.cons_cons (by decide)
          (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 5))))⟩,
      isNgElementary_of_nodup (by decide) _, ?_, ?_⟩
    · change pathDemand N [0, 2, 3, 4, 5] ≤ 10
      simp only [pathDemand_cons, pathDemand_nil]
      norm_num [N]
    · change pathDuration N [0, 2, 3, 4, 5] ≤ 10
      simp only [pathDuration_cons_cons, pathDuration_singleton]
      norm_num [N]
  · change (5 : ℝ) < pathDist N [0, 2, 3, 4, 5]
    simp only [pathDist_cons_cons, pathDist_singleton]
    norm_num [N]
  · change pathDist N [0, 1, 3, 4, 5] ≤ (5 : ℝ)
    simp only [pathDist_cons_cons, pathDist_singleton]
    norm_num [N]

end SpprcDominance

end Papers.arxiv_2112_12769
