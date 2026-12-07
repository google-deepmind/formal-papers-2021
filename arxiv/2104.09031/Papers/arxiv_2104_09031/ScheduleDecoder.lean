module

/- Source paper attribution (adapted work):
   Adapted from: Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat
   Tavassoli, "A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory
   Routing Problem", arXiv:2104.09031 (v2), https://arxiv.org/abs/2104.09031.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2104_09031.Defs

/-!
# Chromosome Schedule Decoder and Constructive Tour-to-MILP Lifting (`arXiv:2104.09031v2`)

Formalizes the delivery-schedule chromosome decoder, exact MILP inventory balance, storage
feasibility reduction to served periods, Fubini holding-duration cost identity, delivery-insertion
storage repair, constructive lifting from admissible vehicle tour schedules to non-split MILP
solutions, and verification of the four-customer explanatory example from Sections 3.1.1 and 3.1.2
of Mahjoob, Fazeli, Milanlouei, and Tavassoli (`arXiv:2104.09031v2`).

## Main declarations (`namespace Papers.arxiv_2104_09031`)

- **Last service period and decoded quantities**:
  `servicePeriodsUpTo`, `lastServicePeriod`,
  `decodedDelivery`, `decodedInventory`,
  `decodedInventory_balance`, `IsChromosomeStorageFeasible`,
  `isChromosomeStorageFeasible_iff_served_periods`.
- **Holding-duration cost identity and insertion repair**:
  `sum_decodedInventory_eq_sum_holding_periods`,
  `sum_holdingCost_decodedInventory_eq`,
  `insertService`, `decodedInventory_insertService_le`,
  `isFirstPeriodServed_const_true`,
  `decodedInventory_const_true_succ`.
- **Tour-to-MILP lifting**:
  `tourArcs`, `tourCost`,
  `IsAdmissibleTourSchedule`, `suffixDeliveryLoad`,
  `decodedMMIRPSolution`,
  `isNonSplitFeasibleMILP_decodedMMIRPSolution`,
  `mmirpObjective_decodedMMIRPSolution`.
- **Explanatory example verification**:
  `explanatoryExampleChromosome`,
  `isFirstPeriodServed_explanatoryExampleChromosome`,
  `decodedDelivery_explanatoryExample_cust0_prod0`,
  `decodedDelivery_explanatoryExample_cust0_prod1`,
  `weightedDelivery_explanatoryExample_cust0_prod0`,
  `weightedDelivery_explanatoryExample_cust0_prod1`,
  `weightedDelivery_explanatoryExample_cust0`,
  `holdingCost_explanatoryExample_cust2`,
  `isChromosomeStorageFeasible_explanatoryExampleChromosome`,
  `explanatoryExampleTours`,
  `isAdmissibleTourSchedule_explanatoryExampleTours`,
  `exists_isNonSplitFeasibleMILP_explanatoryExampleInst`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2104.09031v2`),
Sections 3.1.1 and 3.1.2 (``, ``):

- Solution representation matrix and decoded period shipments: `servicePeriodsUpTo`,
  `lastServicePeriod`, `decodedDelivery`.
- On-hand inventory trajectory, MILP flow conservation, and storage check at served periods:
  `decodedInventory`, `decodedInventory_balance`, `decodedInventory_succ_of_served`,
  `isChromosomeStorageFeasible_iff_served_periods`.
- Holding-duration cost decomposition and storage-repair delivery insertion:
  `sum_decodedInventory_eq_sum_holding_periods`, `sum_holdingCost_decodedInventory_eq`,
  `insertService`, `decodedInventory_insertService_le`.
- Vehicle tour encoding and soundness against Section 2.3 MILP constraints (``–
  ``): `tourArcs`, `tourCost`, `IsAdmissibleTourSchedule`, `decodedMMIRPSolution`,
  `isNonSplitFeasibleMILP_decodedMMIRPSolution`, `mmirpObjective_decodedMMIRPSolution`.
- Explanatory four-customer example verification: `explanatoryExampleChromosome`,
  `decodedDelivery_explanatoryExample_cust0_prod0`,
  `decodedDelivery_explanatoryExample_cust0_prod1`,
  `weightedDelivery_explanatoryExample_cust0`, `holdingCost_explanatoryExample_cust2`,
  `explanatoryExampleTours`, `exists_isNonSplitFeasibleMILP_explanatoryExampleInst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09031

/-! ### Last service period, decoded shipments, and decoded on-hand inventory -/

section ScheduleDecoding

variable {I P V : Type*} {H : ℕ}

/-- All periods `s ≤ t` in which customer `i` is scheduled to receive a delivery under `A`. -/
def servicePeriodsUpTo (A : Chromosome I (H + 1)) (i : I) (t : Fin (H + 1)) :
    Finset (Fin (H + 1)) :=
  Finset.univ.filter (fun s ↦ s ≤ t ∧ A i s = true)

lemma servicePeriodsUpTo_def (A : Chromosome I (H + 1)) (i : I) (t : Fin (H + 1)) :
    servicePeriodsUpTo A i t = Finset.univ.filter (fun s ↦ s ≤ t ∧ A i s = true) := rfl

@[simp, grind =]
lemma mem_servicePeriodsUpTo {A : Chromosome I (H + 1)} {i : I} {t s : Fin (H + 1)} :
    s ∈ servicePeriodsUpTo A i t ↔ s ≤ t ∧ A i s = true := by
  simp [servicePeriodsUpTo]

/-- Whenever `A` satisfies first-period service, `servicePeriodsUpTo A i t` contains `0` and is
nonempty for every customer `i` and period `t`. -/
lemma servicePeriodsUpTo_nonempty {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A)
    (i : I) (t : Fin (H + 1)) :
    (servicePeriodsUpTo A i t).Nonempty :=
  ⟨0, mem_servicePeriodsUpTo.mpr ⟨Fin.zero_le t, (isFirstPeriodServed_iff A).mp hA i⟩⟩

/-- Most recent period `s ≤ t` in which customer `i` is served under first-period-served
chromosome `A`. -/
def lastServicePeriod (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) (i : I)
    (t : Fin (H + 1)) : Fin (H + 1) :=
  (servicePeriodsUpTo A i t).max' (servicePeriodsUpTo_nonempty hA i t)

lemma lastServicePeriod_def (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) (i : I)
    (t : Fin (H + 1)) :
    lastServicePeriod A hA i t =
      (servicePeriodsUpTo A i t).max' (servicePeriodsUpTo_nonempty hA i t) := rfl

/-- `lastServicePeriod A hA i t` belongs to `servicePeriodsUpTo A i t`. -/
lemma lastServicePeriod_mem {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i : I)
    (t : Fin (H + 1)) :
    lastServicePeriod A hA i t ∈ servicePeriodsUpTo A i t :=
  Finset.max'_mem _ (servicePeriodsUpTo_nonempty hA i t)

/-- The last service period up to `t` never exceeds `t`. -/
lemma lastServicePeriod_le {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i : I)
    (t : Fin (H + 1)) :
    lastServicePeriod A hA i t ≤ t :=
  (mem_servicePeriodsUpTo.mp (lastServicePeriod_mem hA i t)).1

/-- Customer `i` is scheduled for service at `lastServicePeriod A hA i t`. -/
lemma served_lastServicePeriod {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i : I)
    (t : Fin (H + 1)) :
    A i (lastServicePeriod A hA i t) = true :=
  (mem_servicePeriodsUpTo.mp (lastServicePeriod_mem hA i t)).2

/-- Any served period `s ≤ t` lies at or before `lastServicePeriod A hA i t`. -/
lemma le_lastServicePeriod_of_served {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A)
    (i : I) {s t : Fin (H + 1)} (hst : s ≤ t) (hs : A i s = true) :
    s ≤ lastServicePeriod A hA i t :=
  Finset.le_max' _ s (mem_servicePeriodsUpTo.mpr ⟨hst, hs⟩)

/-- If customer `i` is served at period `t`, then `lastServicePeriod A hA i t = t`. -/
@[simp, grind =]
lemma lastServicePeriod_eq_self_of_served {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A)
    {i : I} {t : Fin (H + 1)} (ht : A i t = true) :
    lastServicePeriod A hA i t = t :=
  le_antisymm (lastServicePeriod_le hA i t) (le_lastServicePeriod_of_served hA i le_rfl ht)

/-- At period `0`, `lastServicePeriod` is always `0`. -/
@[simp, grind =]
lemma lastServicePeriod_zero {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i : I) :
    lastServicePeriod A hA i 0 = 0 :=
  lastServicePeriod_eq_self_of_served hA ((isFirstPeriodServed_iff A).mp hA i)

/-- The last service period map `t ↦ lastServicePeriod A hA i t` is monotone. -/
lemma monotone_lastServicePeriod {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i : I) :
    Monotone (lastServicePeriod A hA i) :=
  fun _ _ hle ↦
    le_lastServicePeriod_of_served hA i ((lastServicePeriod_le hA i _).trans hle)
      (served_lastServicePeriod hA i _)

/-- Decoded shipment quantity of product `p` delivered to customer `i` in period `s`, aggregating
demands from `s` up to the next scheduled service period. -/
def decodedDelivery (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (s : Fin (H + 1)) (p : P) : ℝ :=
  ∑ u : Fin (H + 1) with lastServicePeriod A hA i u = s, inst.demand i u p

lemma decodedDelivery_def (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (s : Fin (H + 1)) (p : P) :
    decodedDelivery inst A hA i s p =
      ∑ u : Fin (H + 1) with lastServicePeriod A hA i u = s, inst.demand i u p := rfl

@[simp, grind =]
lemma decodedDelivery_apply (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (s : Fin (H + 1)) (p : P) :
    decodedDelivery inst A hA i s p =
      ∑ u : Fin (H + 1) with lastServicePeriod A hA i u = s, inst.demand i u p := rfl

/-- If customer `i` is not served in period `s`, its decoded delivery in period `s` is zero. -/
lemma decodedDelivery_eq_zero_of_not_served (inst : MMIRPInstance I P V (H + 1))
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) {i : I} {s : Fin (H + 1)}
    (hs : A i s = false) (p : P) :
    decodedDelivery inst A hA i s p = 0 := by
  rw [decodedDelivery_apply]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_filter] at hu
  have htrue : A i s = true := hu.2 ▸ served_lastServicePeriod hA i u
  simp [hs] at htrue

/-- Decoded period deliveries are nonnegative whenever all customer demands are nonnegative. -/
lemma decodedDelivery_nonneg (inst : MMIRPInstance I P V (H + 1)) {A : Chromosome I (H + 1)}
    (hA : IsFirstPeriodServed A) {i : I} {p : P} (hd : ∀ u, 0 ≤ inst.demand i u p)
    (s : Fin (H + 1)) :
    0 ≤ decodedDelivery inst A hA i s p := by
  rw [decodedDelivery_apply]
  exact Finset.sum_nonneg fun u _ ↦ hd u

/-- Total decoded delivery to customer `i` over the planning horizon equals total customer demand
across all periods. -/
theorem sum_decodedDelivery_eq_sum_demand (inst : MMIRPInstance I P V (H + 1))
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i : I) (p : P) :
    ∑ s : Fin (H + 1), decodedDelivery inst A hA i s p = ∑ u : Fin (H + 1), inst.demand i u p := by
  simp only [decodedDelivery_apply]
  rw [Finset.sum_fiberwise (Finset.univ : Finset (Fin (H + 1))) (lastServicePeriod A hA i)
    (fun u ↦ inst.demand i u p)]

/-- Decoded on-hand inventory trajectory for customer `i` and product `p` over `Fin (H + 2)`:
`0` before period `0`, and at end of period `t` equal to the sum of future demands `u > t` already
delivered at or before `t`. -/
def decodedInventory (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (t : Fin (H + 2)) (p : P) : ℝ :=
  Fin.cases 0
    (fun s : Fin (H + 1) ↦
      ∑ u : Fin (H + 1) with s < u ∧ lastServicePeriod A hA i u ≤ s, inst.demand i u p)
    t

lemma decodedInventory_def (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (t : Fin (H + 2)) (p : P) :
    decodedInventory inst A hA i t p =
      Fin.cases 0
        (fun s : Fin (H + 1) ↦
          ∑ u : Fin (H + 1) with s < u ∧ lastServicePeriod A hA i u ≤ s, inst.demand i u p)
        t := rfl

@[simp, grind =]
lemma decodedInventory_zero (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (p : P) :
    decodedInventory inst A hA i 0 p = 0 := rfl

@[simp, grind =]
lemma decodedInventory_succ (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (t : Fin (H + 1)) (p : P) :
    decodedInventory inst A hA i t.succ p =
      ∑ u : Fin (H + 1) with t < u ∧ lastServicePeriod A hA i u ≤ t, inst.demand i u p := rfl

/-- Decoded on-hand inventory at the end of the final planning period is zero. -/
lemma decodedInventory_last (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (p : P) :
    decodedInventory inst A hA i (Fin.last (H + 1)) p = 0 := by
  have hlast : (Fin.last (H + 1) : Fin (H + 2)) = (Fin.last H : Fin (H + 1)).succ :=
    Fin.ext rfl
  rw [hlast, decodedInventory_succ]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_filter] at hu
  exact absurd hu.2.1 (not_lt.mpr (Fin.le_last u))

/-- Decoded on-hand inventory is nonnegative at every period whenever demands are nonnegative. -/
lemma decodedInventory_nonneg (inst : MMIRPInstance I P V (H + 1)) {A : Chromosome I (H + 1)}
    (hA : IsFirstPeriodServed A) {i : I} {p : P} (hd : ∀ u, 0 ≤ inst.demand i u p)
    (t : Fin (H + 2)) :
    0 ≤ decodedInventory inst A hA i t p := by
  induction t using Fin.cases with
  | zero => simp
  | succ s =>
    rw [decodedInventory_succ]
    exact Finset.sum_nonneg fun u _ ↦ hd u

/-- Pre-period decoded inventory expressed uniformly for every `t : Fin (H + 1)`. -/
lemma decodedInventory_castSucc (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (t : Fin (H + 1)) (p : P) :
    decodedInventory inst A hA i t.castSucc p =
      ∑ u : Fin (H + 1) with t ≤ u ∧ lastServicePeriod A hA i u < t, inst.demand i u p := by
  induction t using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, decodedInventory_zero]
    symm
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_filter] at hu
    exact absurd hu.2.2 (Fin.not_lt_zero _)
  | succ s =>
    have hcast : s.succ.castSucc = s.castSucc.succ := Fin.ext rfl
    rw [hcast, decodedInventory_succ]
    refine Finset.sum_congr (by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega) (fun _ _ ↦ rfl)

/-- Exact MILP inventory conservation identity for the decoded schedule: pre-period inventory
minus end-of-period inventory plus decoded delivery equals period demand. -/
theorem decodedInventory_balance (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (i : I) (t : Fin (H + 1)) (p : P) :
    decodedInventory inst A hA i t.castSucc p - decodedInventory inst A hA i t.succ p +
        decodedDelivery inst A hA i t p =
      inst.demand i t p := by
  rw [decodedInventory_castSucc, decodedInventory_succ, decodedDelivery_apply]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpoint :
      ∑ u : Fin (H + 1),
          ((if t ≤ u ∧ lastServicePeriod A hA i u < t then inst.demand i u p else 0) -
              (if t < u ∧ lastServicePeriod A hA i u ≤ t then inst.demand i u p else 0) +
            (if lastServicePeriod A hA i u = t then inst.demand i u p else 0)) =
        ∑ u : Fin (H + 1), if u = t then inst.demand i u p else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hle : lastServicePeriod A hA i u ≤ u := lastServicePeriod_le hA i u
    rcases lt_trichotomy u t with hlt_u | rfl | hgt_u
    · have h1 : ¬ t ≤ u := not_le.mpr hlt_u
      have h2 : ¬ t < u := not_lt.mpr hlt_u.le
      have h3 : lastServicePeriod A hA i u ≠ t := ne_of_lt (lt_of_le_of_lt hle hlt_u)
      simp [hlt_u.ne, h1, h2, h3]
    · rcases lt_or_eq_of_le hle with hlt_tau | heq_tau
      · simp [hlt_tau, hlt_tau.ne]
      · simp [heq_tau]
    · rcases lt_trichotomy (lastServicePeriod A hA i u) t with hlt_tau | heq_tau | hgt_tau
      · simp [hgt_u.ne', hgt_u.le, hgt_u, hlt_tau, hlt_tau.le, hlt_tau.ne]
      · simp [hgt_u.ne', hgt_u.le, hgt_u, heq_tau]
      · simp [hgt_u.ne', not_lt.mpr hgt_tau.le, not_le.mpr hgt_tau, hgt_tau.ne']
  rw [hpoint]
  simp

/-- At any served period `s`, pre-period decoded inventory is zero. -/
lemma decodedInventory_castSucc_eq_zero_of_served (inst : MMIRPInstance I P V (H + 1))
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) {i : I} {s : Fin (H + 1)}
    (hs : A i s = true) (p : P) :
    decodedInventory inst A hA i s.castSucc p = 0 := by
  rw [decodedInventory_castSucc]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_filter] at hu
  have hle : s ≤ lastServicePeriod A hA i u := le_lastServicePeriod_of_served hA i hu.2.1 hs
  exact absurd (lt_of_le_of_lt hle hu.2.2) (lt_irrefl s)

/-- At any served period `s`, end-of-period decoded inventory equals decoded delivery minus period
demand. -/
lemma decodedInventory_succ_of_served (inst : MMIRPInstance I P V (H + 1))
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) {i : I} {s : Fin (H + 1)}
    (hs : A i s = true) (p : P) :
    decodedInventory inst A hA i s.succ p =
      decodedDelivery inst A hA i s p - inst.demand i s p := by
  have hbal := decodedInventory_balance inst A hA i s p
  rw [decodedInventory_castSucc_eq_zero_of_served inst hA hs p] at hbal
  linarith

/-- Whenever demands are nonnegative, end-of-period decoded inventory at period `t` is bounded
above by the post-delivery inventory at `lastServicePeriod A hA i t`. -/
lemma decodedInventory_le_at_lastServicePeriod (inst : MMIRPInstance I P V (H + 1))
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) {i : I} {p : P}
    (hd : ∀ u, 0 ≤ inst.demand i u p) (t : Fin (H + 1)) :
    decodedInventory inst A hA i t.succ p ≤
      decodedInventory inst A hA i (lastServicePeriod A hA i t).succ p := by
  simp only [decodedInventory_succ]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ u, lt_of_le_of_lt (lastServicePeriod_le hA i t) hu.2.1, ?_⟩
    exact le_lastServicePeriod_of_served hA i hu.2.2 (served_lastServicePeriod hA i u)
  · intro u _ _
    exact hd u

/-- Storage-capacity feasibility of a first-period-served chromosome: weighted end-of-period
decoded inventory never exceeds customer storage capacity. -/
def IsChromosomeStorageFeasible [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) : Prop :=
  ∀ i : I, ∀ t : Fin (H + 1),
    ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i t.succ p ≤ inst.storageCap i

lemma isChromosomeStorageFeasible_def [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) :
    IsChromosomeStorageFeasible inst A hA =
      (∀ i : I, ∀ t : Fin (H + 1),
        ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i t.succ p ≤
          inst.storageCap i) := rfl

@[simp, grind =]
lemma isChromosomeStorageFeasible_iff [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) :
    IsChromosomeStorageFeasible inst A hA ↔
      ∀ i : I, ∀ t : Fin (H + 1),
        ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i t.succ p ≤
          inst.storageCap i := Iff.rfl

/-- Under nonnegative product weights and nonnegative demands, checking chromosome storage
feasibility at all periods is equivalent to checking `delivery - demand ≤ storageCap` only at
served periods `A i s = true`. -/
theorem isChromosomeStorageFeasible_iff_served_periods [Fintype P]
    (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (hw : ∀ p, 0 ≤ inst.prodWeight p)
    (hd : ∀ i u p, 0 ≤ inst.demand i u p) :
    IsChromosomeStorageFeasible inst A hA ↔
      ∀ i : I, ∀ s : Fin (H + 1), A i s = true →
        ∑ p : P, inst.prodWeight p * (decodedDelivery inst A hA i s p - inst.demand i s p) ≤
          inst.storageCap i := by
  constructor
  · intro hfeas i s hs
    have hsum :
        ∑ p : P, inst.prodWeight p * (decodedDelivery inst A hA i s p - inst.demand i s p) =
          ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i s.succ p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [decodedInventory_succ_of_served inst hA hs p]
    rw [hsum]
    exact (isChromosomeStorageFeasible_iff inst A hA).mp hfeas i s
  · intro hserved
    rw [isChromosomeStorageFeasible_iff]
    intro i t
    set s := lastServicePeriod A hA i t
    have hs : A i s = true := served_lastServicePeriod hA i t
    have hstep :
        ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i t.succ p ≤
          ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i s.succ p := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (decodedInventory_le_at_lastServicePeriod inst hA (fun u ↦ hd i u p) t) (hw p)
    have hsub :
        ∑ p : P, inst.prodWeight p * decodedInventory inst A hA i s.succ p =
          ∑ p : P, inst.prodWeight p * (decodedDelivery inst A hA i s p - inst.demand i s p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [decodedInventory_succ_of_served inst hA hs p]
    exact hstep.trans (hsub ▸ hserved i s hs)

end ScheduleDecoding

/-! ### Holding-duration cost identity and delivery-insertion repair -/

section HoldingCostAndRepair

variable {I P V : Type*} {H : ℕ}

/-- Fubini summation identity equating total end-of-period decoded inventory to demand weighted by
the number of storage periods `(u : ℕ) - (lastServicePeriod A hA i u : ℕ)`. -/
theorem sum_decodedInventory_eq_sum_holding_periods (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) (i : I) (p : P) :
    ∑ t : Fin (H + 1), decodedInventory inst A hA i t.succ p =
      ∑ u : Fin (H + 1),
        ((u : ℕ) - (lastServicePeriod A hA i u : ℕ) : ℝ) * inst.demand i u p := by
  simp only [decodedInventory_succ, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilter :
      (Finset.univ.filter (fun t : Fin (H + 1) ↦ t < u ∧ lastServicePeriod A hA i u ≤ t)).card =
        (u : ℕ) - (lastServicePeriod A hA i u : ℕ) := by
    have himg :
        (Finset.univ.filter
            (fun t : Fin (H + 1) ↦ t < u ∧ lastServicePeriod A hA i u ≤ t)).map
            Fin.valEmbedding =
          Finset.Ico (lastServicePeriod A hA i u : ℕ) (u : ℕ) := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨fun ⟨_, ⟨hlt, hle⟩, h⟩ ↦ h ▸ ⟨hle, hlt⟩,
        fun ⟨hle, hlt⟩ ↦ ⟨⟨k, lt_trans hlt u.isLt⟩, ⟨hlt, hle⟩, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, himg, Nat.card_Ico]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilter,
    Nat.cast_sub (Fin.le_def.mp (lastServicePeriod_le hA i u))]

/-- Multi-product weighted holding-cost identity over the horizon for customer `i`. -/
theorem sum_holdingCost_decodedInventory_eq [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A) (i : I) :
    ∑ t : Fin (H + 1), ∑ p : P, inst.holdingCost i p * decodedInventory inst A hA i t.succ p =
      ∑ u : Fin (H + 1),
        ((u : ℕ) - (lastServicePeriod A hA i u : ℕ) : ℝ) *
          ∑ p : P, inst.holdingCost i p * inst.demand i u p := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_decodedInventory_eq_sum_holding_periods, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Delivery-insertion repair operator setting chromosome entry `(i₀, t₀)` to `true`. -/
def insertService [DecidableEq I] (A : Chromosome I (H + 1)) (i₀ : I) (t₀ : Fin (H + 1)) :
    Chromosome I (H + 1) :=
  fun i t ↦ if i = i₀ ∧ t = t₀ then true else A i t

lemma insertService_def [DecidableEq I] (A : Chromosome I (H + 1)) (i₀ : I) (t₀ : Fin (H + 1)) :
    insertService A i₀ t₀ = fun i t ↦ if i = i₀ ∧ t = t₀ then true else A i t := rfl

@[simp, grind =]
lemma insertService_apply [DecidableEq I] (A : Chromosome I (H + 1)) (i₀ : I) (t₀ : Fin (H + 1))
    (i : I) (t : Fin (H + 1)) :
    insertService A i₀ t₀ i t = if i = i₀ ∧ t = t₀ then true else A i t := rfl

/-- Inserting a delivery preserves first-period service feasibility. -/
lemma isFirstPeriodServed_insertService [DecidableEq I] {A : Chromosome I (H + 1)}
    (hA : IsFirstPeriodServed A) (i₀ : I) (t₀ : Fin (H + 1)) :
    IsFirstPeriodServed (insertService A i₀ t₀) := by
  rw [isFirstPeriodServed_iff]
  intro i
  rw [insertService_apply]
  split_ifs with h
  · rfl
  · exact (isFirstPeriodServed_iff A).mp hA i

/-- Inserting a delivery never decreases `lastServicePeriod`. -/
lemma lastServicePeriod_le_insertService [DecidableEq I] {A : Chromosome I (H + 1)}
    (hA : IsFirstPeriodServed A) (i₀ : I) (t₀ : Fin (H + 1)) (i : I) (t : Fin (H + 1)) :
    lastServicePeriod A hA i t ≤
      lastServicePeriod (insertService A i₀ t₀) (isFirstPeriodServed_insertService hA i₀ t₀)
        i t := by
  apply le_lastServicePeriod_of_served _ i (lastServicePeriod_le hA i t)
  rw [insertService_apply]
  split_ifs
  · rfl
  · exact served_lastServicePeriod hA i t

/-- Under nonnegative demands, inserting a delivery monotonically decreases decoded on-hand
inventory at every period. -/
theorem decodedInventory_insertService_le [DecidableEq I] (inst : MMIRPInstance I P V (H + 1))
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i₀ : I) (t₀ : Fin (H + 1))
    {i : I} {p : P} (hd : ∀ u, 0 ≤ inst.demand i u p) (t : Fin (H + 2)) :
    decodedInventory inst (insertService A i₀ t₀) (isFirstPeriodServed_insertService hA i₀ t₀)
        i t p ≤
      decodedInventory inst A hA i t p := by
  induction t using Fin.cases with
  | zero => simp
  | succ s =>
    simp only [decodedInventory_succ]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ u, hu.2.1,
        (lastServicePeriod_le_insertService hA i₀ t₀ i u).trans hu.2.2⟩
    · intro u _ _
      exact hd u

/-- The all-ones chromosome serving every customer in every period satisfies
`IsFirstPeriodServed`. -/
lemma isFirstPeriodServed_const_true (I : Type*) (H : ℕ) :
    IsFirstPeriodServed (fun (_ : I) (_ : Fin (H + 1)) ↦ true) :=
  (isFirstPeriodServed_iff _).mpr fun _ ↦ rfl

/-- Serving every customer in every period yields zero end-of-period inventory everywhere. -/
theorem decodedInventory_const_true_succ (inst : MMIRPInstance I P V (H + 1)) (i : I)
    (t : Fin (H + 1)) (p : P) :
    decodedInventory inst (fun (_ : I) (_ : Fin (H + 1)) ↦ true)
        (isFirstPeriodServed_const_true I H) i t.succ p =
      0 := by
  rw [decodedInventory_succ]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_filter] at hu
  have hself : lastServicePeriod (fun (_ : I) (_ : Fin (H + 1)) ↦ true)
      (isFirstPeriodServed_const_true I H) i u = u :=
    lastServicePeriod_eq_self_of_served _ rfl
  rw [hself] at hu
  exact absurd (lt_of_lt_of_le hu.2.1 hu.2.2) (lt_irrefl t)

end HoldingCostAndRepair

/-! ### Constructive tour-to-MILP lifting theorem -/

section TourToMILPLifting

variable {I P V : Type*} {H : ℕ}

/-- Sequence of directed depot-anchored arcs `(none, some c₁), ..., (some cₘ, none)` for a
customer visit list `l : List I` (`[]` for an idle vehicle). -/
def tourArcs : List I → List (Option I × Option I)
  | [] => []
  | c :: cs => List.zip (none :: (c :: cs).map some) ((c :: cs).map some ++ [none])

/-- An idle vehicle tour `[]` induces no directed network arcs. -/
lemma tourArcs_nil : tourArcs ([] : List I) = [] := rfl

/-- Directed depot-anchored arcs of a non-empty vehicle tour `c :: cs`. -/
lemma tourArcs_cons (c : I) (cs : List I) :
    tourArcs (c :: cs) =
      List.zip (none :: (c :: cs).map some) ((c :: cs).map some ++ [none]) := rfl

/-- Total travel cost incurred along the directed arcs of tour `l`. -/
def tourCost (c : Option I → Option I → ℝ) (l : List I) : ℝ :=
  ((tourArcs l).map (fun e ↦ c e.1 e.2)).sum

lemma tourCost_def (c : Option I → Option I → ℝ) (l : List I) :
    tourCost c l = ((tourArcs l).map (fun e ↦ c e.1 e.2)).sum := rfl

@[simp, grind =]
lemma tourCost_apply (c : Option I → Option I → ℝ) (l : List I) :
    tourCost c l = ((tourArcs l).map (fun e ↦ c e.1 e.2)).sum := rfl

/-- An idle vehicle tour `[]` incurs zero travel cost. -/
lemma tourCost_nil (c : Option I → Option I → ℝ) : tourCost c [] = 0 := rfl

/-- Admissibility of a vehicle tour schedule `tours : V → Fin (H + 1) → List I` relative to a
chromosome `A`: simple per-vehicle tours, disjoint vehicles per period, exact coverage of served
customers, and vehicle loading capacity satisfaction. -/
def IsAdmissibleTourSchedule [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) : Prop :=
  (∀ v t, (tours v t).Nodup) ∧
    (∀ t v₁ v₂, v₁ ≠ v₂ → List.Disjoint (tours v₁ t) (tours v₂ t)) ∧
    (∀ i t, (∃ v, i ∈ tours v t) ↔ A i t = true) ∧
    (∀ v t,
      ((tours v t).map
          (fun i ↦ ∑ p : P, inst.prodWeight p * decodedDelivery inst A hA i t p)).sum ≤
        inst.vehicleCap v)

lemma isAdmissibleTourSchedule_def [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) :
    IsAdmissibleTourSchedule inst A hA tours =
      ((∀ v t, (tours v t).Nodup) ∧
        (∀ t v₁ v₂, v₁ ≠ v₂ → List.Disjoint (tours v₁ t) (tours v₂ t)) ∧
        (∀ i t, (∃ v, i ∈ tours v t) ↔ A i t = true) ∧
        (∀ v t,
          ((tours v t).map
              (fun i ↦ ∑ p : P, inst.prodWeight p * decodedDelivery inst A hA i t p)).sum ≤
            inst.vehicleCap v)) := rfl

@[simp, grind =]
lemma isAdmissibleTourSchedule_iff [Fintype P] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) :
    IsAdmissibleTourSchedule inst A hA tours ↔
      (∀ v t, (tours v t).Nodup) ∧
        (∀ t v₁ v₂, v₁ ≠ v₂ → List.Disjoint (tours v₁ t) (tours v₂ t)) ∧
        (∀ i t, (∃ v, i ∈ tours v t) ↔ A i t = true) ∧
        (∀ v t,
          ((tours v t).map
              (fun i ↦ ∑ p : P, inst.prodWeight p * decodedDelivery inst A hA i t p)).sum ≤
            inst.vehicleCap v) := Iff.rfl

/-- Suffix delivery load along tour `l` entering node `w`, summing `q` over customers visited at
or after `w` (and `0` upon returning to the depot `none` or outside `l`). -/
def suffixDeliveryLoad [DecidableEq I] (q : I → ℝ) : List I → Option I → ℝ
  | _, none => 0
  | [], some _ => 0
  | c :: cs, some i =>
    if i = c then ((c :: cs).map q).sum else suffixDeliveryLoad q cs (some i)

@[simp]
lemma suffixDeliveryLoad_none [DecidableEq I] (q : I → ℝ) (l : List I) :
    suffixDeliveryLoad q l none = 0 := by
  cases l <;> rfl

@[simp]
lemma suffixDeliveryLoad_nil [DecidableEq I] (q : I → ℝ) (w : Option I) :
    suffixDeliveryLoad q [] w = 0 := by
  cases w <;> rfl

/-- Suffix delivery load is nonnegative whenever customer delivery quantities are nonnegative. -/
lemma suffixDeliveryLoad_nonneg [DecidableEq I] {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) :
    ∀ (l : List I) (w : Option I), 0 ≤ suffixDeliveryLoad q l w
  | _, none => by simp
  | [], some _ => by simp
  | c :: cs, some i => by
    unfold suffixDeliveryLoad
    split_ifs
    · exact List.sum_nonneg (fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨j, _, rfl⟩
        exact hq j)
    · exact suffixDeliveryLoad_nonneg hq cs (some i)

/-- Suffix delivery load entering any node is bounded above by the total tour delivery load. -/
lemma suffixDeliveryLoad_le_sum [DecidableEq I] {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) :
    ∀ (l : List I) (w : Option I), suffixDeliveryLoad q l w ≤ (l.map q).sum
  | [], w => by
    simp only [suffixDeliveryLoad_nil, List.map_nil, List.sum_nil, le_rfl]
  | c :: cs, none => by
    simp only [suffixDeliveryLoad_none, List.map_cons, List.sum_cons]
    exact add_nonneg (hq c) (List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨j, _, rfl⟩
      exact hq j)
  | c :: cs, some i => by
    unfold suffixDeliveryLoad
    split_ifs with hic
    · exact le_rfl
    · have hih := suffixDeliveryLoad_le_sum hq cs (some i)
      simp only [List.map_cons, List.sum_cons]
      linarith [hq c]

/-- Constructive MILP solution induced by a first-period-served chromosome `A` and an admissible
vehicle tour schedule `tours`. -/
def decodedMMIRPSolution [DecidableEq I] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) : MMIRPSolution I P V (H + 1) where
  route v t u w := if (u, w) ∈ tourArcs (tours v t) then 1 else 0
  load v t p u w :=
    if (u, w) ∈ tourArcs (tours v t) then
      suffixDeliveryLoad (fun i ↦ decodedDelivery inst A hA i t p) (tours v t) w
    else 0
  inventory := decodedInventory inst A hA

lemma decodedMMIRPSolution_def [DecidableEq I] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) :
    decodedMMIRPSolution inst A hA tours =
      { route := fun v t u w ↦ if (u, w) ∈ tourArcs (tours v t) then 1 else 0
        load := fun v t p u w ↦
          if (u, w) ∈ tourArcs (tours v t) then
            suffixDeliveryLoad (fun i ↦ decodedDelivery inst A hA i t p) (tours v t) w
          else 0
        inventory := decodedInventory inst A hA } := rfl

@[simp, grind =]
lemma decodedMMIRPSolution_route [DecidableEq I] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) (v : V) (t : Fin (H + 1)) (u w : Option I) :
    (decodedMMIRPSolution inst A hA tours).route v t u w =
      if (u, w) ∈ tourArcs (tours v t) then 1 else 0 := rfl

@[simp, grind =]
lemma decodedMMIRPSolution_load [DecidableEq I] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) (v : V) (t : Fin (H + 1)) (p : P) (u w : Option I) :
    (decodedMMIRPSolution inst A hA tours).load v t p u w =
      if (u, w) ∈ tourArcs (tours v t) then
        suffixDeliveryLoad (fun i ↦ decodedDelivery inst A hA i t p) (tours v t) w
      else 0 := rfl

@[simp, grind =]
lemma decodedMMIRPSolution_inventory [DecidableEq I] (inst : MMIRPInstance I P V (H + 1))
    (A : Chromosome I (H + 1)) (hA : IsFirstPeriodServed A)
    (tours : V → Fin (H + 1) → List I) :
    (decodedMMIRPSolution inst A hA tours).inventory = decodedInventory inst A hA := rfl

private lemma tourArcs_map_fst (l : List I) :
    (tourArcs l).map Prod.fst =
      match l with
      | [] => []
      | c :: cs => none :: (c :: cs).map some := by
  cases l with
  | nil => rfl
  | cons c cs =>
    rw [tourArcs_cons, List.map_fst_zip]
    simp

private lemma tourArcs_map_snd (l : List I) :
    (tourArcs l).map Prod.snd =
      match l with
      | [] => []
      | c :: cs => (c :: cs).map some ++ [none] := by
  cases l with
  | nil => rfl
  | cons c cs =>
    rw [tourArcs_cons, List.map_snd_zip]
    simp

private lemma tourArcs_map_fst_nodup {l : List I} (hl : l.Nodup) :
    ((tourArcs l).map Prod.fst).Nodup := by
  rw [tourArcs_map_fst]
  cases l with
  | nil => exact List.nodup_nil
  | cons c cs =>
    refine List.nodup_cons.mpr ⟨?_, hl.map (fun _ _ h ↦ Option.some.inj h)⟩
    intro h
    rcases List.mem_map.mp h with ⟨a, _, ha⟩
    cases ha

private lemma tourArcs_map_snd_nodup {l : List I} (hl : l.Nodup) :
    ((tourArcs l).map Prod.snd).Nodup := by
  rw [tourArcs_map_snd]
  cases l with
  | nil => exact List.nodup_nil
  | cons c cs =>
    refine List.nodup_append.mpr
      ⟨hl.map (fun _ _ h ↦ Option.some.inj h), List.nodup_singleton none, ?_⟩
    intro x hx b hb hxb
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rw [List.mem_singleton] at hb
    rw [hb] at hxb
    cases hxb

private lemma tourArcs_nodup {l : List I} (hl : l.Nodup) : (tourArcs l).Nodup :=
  List.Nodup.of_map Prod.fst (tourArcs_map_fst_nodup hl)

private lemma tourArcs_map_fst_perm_snd (l : List I) :
    List.Perm ((tourArcs l).map Prod.fst) ((tourArcs l).map Prod.snd) := by
  rw [tourArcs_map_fst, tourArcs_map_snd]
  cases l with
  | nil => exact List.Perm.refl []
  | cons c cs =>
    simpa using (List.perm_append_singleton none ((c :: cs).map some)).symm

private lemma mem_tourArcs_map_fst_some {l : List I} {i : I} :
    some i ∈ (tourArcs l).map Prod.fst ↔ i ∈ l := by
  rw [tourArcs_map_fst]
  cases l with
  | nil => simp
  | cons c cs => simp

private lemma mem_tourArcs_map_snd_some {l : List I} {i : I} :
    some i ∈ (tourArcs l).map Prod.snd ↔ i ∈ l := by
  rw [tourArcs_map_snd]
  cases l with
  | nil => simp
  | cons c cs => simp

private lemma eq_of_mem_map_nodup {γ α : Type*} {L : List γ} {f : γ → α}
    (hL : (L.map f).Nodup) {x y : γ} (hx : x ∈ L) (hy : y ∈ L) (hxy : f x = f y) : x = y := by
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hL
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with hye | hy'
    · exact hye.symm
    · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hL.1
    · exact absurd ((hxy.trans (congrArg f hye)) ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hL.1
    · exact ih hL.2 hx' hy'

private lemma sum_ite_mem_fst [Fintype I] [DecidableEq I] {L : List (Option I × Option I)}
    (hL : (L.map Prod.fst).Nodup) (u : Option I) (a : ℝ) :
    (∑ w : Option I, if (u, w) ∈ L then a else 0) = if u ∈ L.map Prod.fst then a else 0 := by
  by_cases hu : u ∈ L.map Prod.fst
  · rcases List.mem_map.mp hu with ⟨⟨u', w₀⟩, hm, hu'⟩
    dsimp only at hu'; subst hu'
    have huniq : ∀ w : Option I, (u', w) ∈ L ↔ w = w₀ := fun w ↦
      ⟨fun hw ↦ congrArg Prod.snd (eq_of_mem_map_nodup hL hw hm rfl), fun hw ↦ hw ▸ hm⟩
    simp only [hu, ↓reduceIte]
    calc
      ∑ w : Option I, (if (u', w) ∈ L then a else 0)
        = ∑ w : Option I, (if w = w₀ then a else 0) :=
          Finset.sum_congr rfl fun w _ ↦ by simp [huniq w]
      _ = a := by simp
  · simp only [hu, ↓reduceIte]
    exact Finset.sum_eq_zero fun w _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (List.mem_map.mpr ⟨(u, w), h, rfl⟩) hu

private lemma sum_ite_mem_snd [Fintype I] [DecidableEq I] {L : List (Option I × Option I)}
    (hL : (L.map Prod.snd).Nodup) (u : Option I) (a : ℝ) :
    (∑ k : Option I, if (k, u) ∈ L then a else 0) = if u ∈ L.map Prod.snd then a else 0 := by
  by_cases hu : u ∈ L.map Prod.snd
  · rcases List.mem_map.mp hu with ⟨⟨k₀, u'⟩, hm, hu'⟩
    dsimp only at hu'; subst hu'
    have huniq : ∀ k : Option I, (k, u') ∈ L ↔ k = k₀ := fun k ↦
      ⟨fun hk ↦ congrArg Prod.fst (eq_of_mem_map_nodup hL hk hm rfl), fun hk ↦ hk ▸ hm⟩
    simp only [hu, ↓reduceIte]
    calc
      ∑ k : Option I, (if (k, u') ∈ L then a else 0)
        = ∑ k : Option I, (if k = k₀ then a else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [huniq k]
      _ = a := by simp
  · simp only [hu, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (List.mem_map.mpr ⟨(k, u), h, rfl⟩) hu

private lemma mem_tourArcs_cons_some_left {c : I} {cs : List I} {i : I} (hne : i ≠ c)
    (k : Option I) :
    (some i, k) ∈ tourArcs (c :: cs) ↔ (some i, k) ∈ tourArcs cs := by
  cases cs with
  | nil => simp [tourArcs_cons, tourArcs_nil, hne]
  | cons c₂ cs' =>
    have h1 : tourArcs (c :: c₂ :: cs') = (none, some c) :: (some c, some c₂) ::
        List.zip (some c₂ :: cs'.map some) (cs'.map some ++ [none]) := by rw [tourArcs_cons]; rfl
    have h2 : tourArcs (c₂ :: cs') = (none, some c₂) ::
        List.zip (some c₂ :: cs'.map some) (cs'.map some ++ [none]) := by rw [tourArcs_cons]; rfl
    rw [h1, h2]
    simp [hne]

private lemma sum_outflow_tourArcs_some [Fintype I] [DecidableEq I] (q : I → ℝ) :
    ∀ (l : List I), l.Nodup → ∀ (i : I),
      (∑ k : Option I,
          if (some i, k) ∈ tourArcs l then suffixDeliveryLoad q l k else 0) =
        if i ∈ l then suffixDeliveryLoad q l (some i) - q i else 0
  | [], _, i => by simp [tourArcs_nil]
  | c :: cs, hl, i => by
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hc, hcs⟩
    by_cases hic : i = c
    · subst hic
      cases cs with
      | nil =>
        have hsingleton : tourArcs [i] = [(none, some i), (some i, none)] := rfl
        have hsum : ∀ k : Option I,
            (if (some i, k) ∈ tourArcs [i] then suffixDeliveryLoad q [i] k else 0) = 0 := by
          intro k; rw [hsingleton]; cases k <;> simp
        simp [Finset.sum_congr rfl fun k _ ↦ hsum k, suffixDeliveryLoad]
      | cons c₂ cs' =>
        have hc₂ne : c₂ ≠ i := fun h ↦ hc (h ▸ List.mem_cons_self)
        have hmem_fst : (some i, some c₂) ∈ tourArcs (i :: c₂ :: cs') := by
          rw [tourArcs_cons]; simp
        have hcongr : ∀ k : Option I,
            (if (some i, k) ∈ tourArcs (i :: c₂ :: cs') then
                suffixDeliveryLoad q (i :: c₂ :: cs') k else 0) =
              if k = some c₂ then ((c₂ :: cs').map q).sum else 0 := by
          intro k
          by_cases hk : k = some c₂
          · subst hk; simp only [hmem_fst, ↓reduceIte, suffixDeliveryLoad, hc₂ne]
          · have hnot : (some i, k) ∉ tourArcs (i :: c₂ :: cs') := fun h ↦
              hk (congrArg Prod.snd
                (eq_of_mem_map_nodup (tourArcs_map_fst_nodup (List.nodup_cons.mpr ⟨hc, hcs⟩))
                  h hmem_fst rfl))
            simp [hnot, hk]
        rw [Finset.sum_congr rfl fun k _ ↦ hcongr k, Finset.sum_ite_eq']
        simp [suffixDeliveryLoad, List.map_cons, List.sum_cons]
    · have hcongr : ∀ k : Option I,
          (if (some i, k) ∈ tourArcs (c :: cs) then suffixDeliveryLoad q (c :: cs) k else 0) =
            if (some i, k) ∈ tourArcs cs then suffixDeliveryLoad q cs k else 0 := by
        intro k
        by_cases hk : (some i, k) ∈ tourArcs cs
        · have hk' := (mem_tourArcs_cons_some_left hic k).mpr hk
          simp only [hk, hk', ↓reduceIte]
          cases k with
          | none => simp
          | some j =>
            have hjne : j ≠ c := fun h ↦ hc (h ▸ mem_tourArcs_map_snd_some.mp
              (List.mem_map.mpr ⟨(some i, some j), hk, rfl⟩))
            simp [suffixDeliveryLoad, hjne]
        · have hk' : (some i, k) ∉ tourArcs (c :: cs) :=
            fun h ↦ hk ((mem_tourArcs_cons_some_left hic k).mp h)
          simp [hk, hk']
      rw [Finset.sum_congr rfl fun k _ ↦ hcongr k, sum_outflow_tourArcs_some q cs hcs i]
      simp [hic, suffixDeliveryLoad]

private lemma net_tourEdgeLoad_some [Fintype I] [DecidableEq I] (q : I → ℝ) {l : List I}
    (hl : l.Nodup) (i : I) :
    (∑ j : Option I,
        if (j, some i) ∈ tourArcs l then suffixDeliveryLoad q l (some i) else 0) -
      (∑ k : Option I,
        if (some i, k) ∈ tourArcs l then suffixDeliveryLoad q l k else 0) =
      if i ∈ l then q i else 0 := by
  simp only [sum_ite_mem_snd (tourArcs_map_snd_nodup hl) (some i) (suffixDeliveryLoad q l (some i)),
    sum_outflow_tourArcs_some q l hl i, mem_tourArcs_map_snd_some]
  split_ifs <;> ring

private lemma mem_tourArcs_none_left (l : List I) (i : I) :
    (none, some i) ∈ tourArcs l ↔ match l with | [] => False | c :: _ => i = c := by
  cases l with
  | nil => simp [tourArcs_nil]
  | cons c cs =>
    rw [tourArcs_cons]
    have hzip :
        List.zip (none :: (c :: cs).map some) ((c :: cs).map some ++ [none]) =
          (none, some c) :: List.zip ((c :: cs).map some) (cs.map some ++ [none]) := by
      simp [List.map_cons]
    rw [hzip, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Option.some.inj (Prod.mk.inj h).2
      · have hmem := List.of_mem_zip h
        have hnone : (none : Option I) ∈ (c :: cs).map some := hmem.1
        simp at hnone
    · rintro rfl
      exact Or.inl rfl

private lemma sum_list_nodup_eq {α : Type*} [Fintype α] [DecidableEq α] {L : List α}
    (hL : L.Nodup) (f : α → ℝ) :
    (∑ x : α, if x ∈ L then f x else 0) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hL
    have hstep : ∀ x : α,
        (if x ∈ a :: tl then f x else 0) =
          (if x = a then f a else 0) + (if x ∈ tl then f x else 0) := by
      intro x
      rcases eq_or_ne x a with rfl | hne
      · simp [hL.1]
      · simp [List.mem_cons, hne]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ih hL.2, List.map_cons, List.sum_cons]

private lemma netNodeDelivery_decodedMMIRPSolution [Fintype I] [DecidableEq I] [Fintype V]
    (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (tours : V → Fin (H + 1) → List I)
    (hnodup : ∀ v t, (tours v t).Nodup)
    (hdisj : ∀ t v₁ v₂, v₁ ≠ v₂ → List.Disjoint (tours v₁ t) (tours v₂ t))
    (hcov : ∀ i t, (∃ v, i ∈ tours v t) ↔ A i t = true)
    (i : I) (t : Fin (H + 1)) (p : P) :
    netNodeDelivery (decodedMMIRPSolution inst A hA tours) t p (some i) =
      decodedDelivery inst A hA i t p := by
  classical
  rw [netNodeDelivery_apply]
  have hterm : ∀ v : V,
      netVehicleDelivery (decodedMMIRPSolution inst A hA tours) v t p (some i) =
        if i ∈ tours v t then decodedDelivery inst A hA i t p else 0 := by
    intro v
    rw [netVehicleDelivery_apply]
    simp only [decodedMMIRPSolution_load]
    exact net_tourEdgeLoad_some (fun j ↦ decodedDelivery inst A hA j t p) (hnodup v t) i
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  by_cases hserv : A i t = true
  · obtain ⟨v₀, hv₀⟩ := (hcov i t).mpr hserv
    have huniq : ∀ v : V, i ∈ tours v t ↔ v = v₀ := fun v ↦
      ⟨fun hv ↦ by by_contra hne; exact hdisj t v v₀ hne hv hv₀, fun hv ↦ hv ▸ hv₀⟩
    calc
      ∑ v : V, (if i ∈ tours v t then decodedDelivery inst A hA i t p else 0)
        = ∑ v : V, (if v = v₀ then decodedDelivery inst A hA i t p else 0) :=
          Finset.sum_congr rfl fun v _ ↦ by simp [huniq v]
      _ = decodedDelivery inst A hA i t p := by simp
  · have hfalse : A i t = false := Bool.eq_false_iff.mpr hserv
    have hnone : ∀ v : V, i ∉ tours v t := fun v hv ↦ hserv ((hcov i t).mp ⟨v, hv⟩)
    calc
      ∑ v : V, (if i ∈ tours v t then decodedDelivery inst A hA i t p else 0)
        = 0 := Finset.sum_eq_zero fun v _ ↦ by simp [hnone v]
      _ = decodedDelivery inst A hA i t p :=
        (decodedDelivery_eq_zero_of_not_served inst hA hfalse p).symm

/-- **Main Decoder Soundness Theorem**: Every first-period-served chromosome `A` that is storage
feasible and paired with an admissible vehicle tour schedule `tours` lifts constructively via
`decodedMMIRPSolution` to a non-split MILP-feasible solution whenever `inst.IsWellPosed` and
initial inventories are zero. -/
theorem isNonSplitFeasibleMILP_decodedMMIRPSolution [Fintype I] [DecidableEq I] [Fintype P]
    [Fintype V] (inst : MMIRPInstance I P V (H + 1)) (hinst : inst.IsWellPosed)
    (hInit : ∀ i p, inst.initInventory i p = 0) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (hStorage : IsChromosomeStorageFeasible inst A hA)
    (tours : V → Fin (H + 1) → List I) (htours : IsAdmissibleTourSchedule inst A hA tours) :
    IsNonSplitFeasibleMILP inst (decodedMMIRPSolution inst A hA tours) := by
  classical
  rcases (isAdmissibleTourSchedule_iff inst A hA tours).mp htours with
    ⟨hnodup, hdisj, hcov, hcap⟩
  set sol := decodedMMIRPSolution inst A hA tours
  have hOut : IsOutDegreeBounded sol := by
    rw [isOutDegreeBounded_iff]
    intro u t v
    simp only [sol, decodedMMIRPSolution_route,
      sum_ite_mem_fst (tourArcs_map_fst_nodup (hnodup v t)) u 1]
    split_ifs <;> norm_num
  have hCons : IsRouteFlowConserved sol := by
    rw [isRouteFlowConserved_iff]
    intro u t v
    simp only [sol, decodedMMIRPSolution_route,
      sum_ite_mem_fst (tourArcs_map_fst_nodup (hnodup v t)) u 1,
      sum_ite_mem_snd (tourArcs_map_snd_nodup (hnodup v t)) u 1]
    simp [(tourArcs_map_fst_perm_snd (tours v t)).mem_iff]
  have hVehCap : IsVehicleCapacityBounded inst sol := by
    rw [isVehicleCapacityBounded_iff]
    intro u w t v
    simp only [sol, decodedMMIRPSolution_load, decodedMMIRPSolution_route]
    by_cases he : (u, w) ∈ tourArcs (tours v t)
    · simp only [he, ↓reduceIte, mul_one]
      have h1 :
          ∑ p : P, inst.prodWeight p *
              suffixDeliveryLoad (fun i ↦ decodedDelivery inst A hA i t p) (tours v t) w ≤
            ∑ p : P, inst.prodWeight p *
              ((tours v t).map (fun i ↦ decodedDelivery inst A hA i t p)).sum :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (suffixDeliveryLoad_le_sum
            (fun i ↦ decodedDelivery_nonneg inst hA (fun u' ↦ hinst.demand_nonneg i u' p) t)
            (tours v t) w)
          (hinst.prodWeight_nonneg p)
      have h2 :
          ∑ p : P, inst.prodWeight p *
              ((tours v t).map (fun i ↦ decodedDelivery inst A hA i t p)).sum =
            ((tours v t).map
              (fun i ↦ ∑ p : P, inst.prodWeight p * decodedDelivery inst A hA i t p)).sum := by
        induction (tours v t) with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      exact h1.trans (h2 ▸ hcap v t)
    · simp [he]
  have hCustFlow : IsCustomerFlowNonneg inst sol := by
    rw [isCustomerFlowNonneg_iff]
    intro i t v p
    simp only [sol, decodedMMIRPSolution_load]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub,
      net_tourEdgeLoad_some (fun j ↦ decodedDelivery inst A hA j t p) (hnodup v t) i]
    refine mul_nonneg (hinst.prodWeight_nonneg p) ?_
    split_ifs
    · exact decodedDelivery_nonneg inst hA (fun u ↦ hinst.demand_nonneg i u p) t
    · exact le_rfl
  have hInvBal : IsInventoryBalanced inst sol := by
    rw [isInventoryBalanced_iff]
    refine ⟨fun i p ↦ by simp [sol, decodedMMIRPSolution_inventory, decodedInventory_zero,
      hInit i p], fun i t p ↦ ?_⟩
    rw [netNodeDelivery_decodedMMIRPSolution inst A hA tours hnodup hdisj hcov i t p]
    exact decodedInventory_balance inst A hA i t p
  have hStor : IsStorageCapacityBounded inst sol := by
    rw [isStorageCapacityBounded_iff]
    exact (isChromosomeStorageFeasible_iff inst A hA).mp hStorage
  have hBin : IsBinaryRoute sol := by
    rw [isBinaryRoute_iff]
    intro u w t v
    simp only [sol, decodedMMIRPSolution_route]
    split_ifs <;> simp
  have hNonneg : IsNonnegLoadInventory sol := by
    rw [isNonnegLoadInventory_iff]
    refine ⟨fun i t p ↦ decodedInventory_nonneg inst hA (fun u ↦ hinst.demand_nonneg i u p) t,
      fun u w p t v ↦ ?_⟩
    simp only [sol, decodedMMIRPSolution_load]
    split_ifs
    · exact suffixDeliveryLoad_nonneg
        (fun j ↦ decodedDelivery_nonneg inst hA (fun u' ↦ hinst.demand_nonneg j u' p) t)
        (tours v t) w
    · exact le_rfl
  have hNonSplit : IsNonSplitRouted sol := by
    rw [isNonSplitRouted_iff]
    intro i t
    have hvterm : ∀ v : V,
        (∑ w : Option I, sol.route v t (some i) w) = if i ∈ tours v t then 1 else 0 := fun v ↦ by
      simp only [sol, decodedMMIRPSolution_route,
        sum_ite_mem_fst (tourArcs_map_fst_nodup (hnodup v t)) (some i) 1,
        mem_tourArcs_map_fst_some]
    rw [Finset.sum_congr rfl fun v _ ↦ hvterm v]
    by_cases hex : ∃ v, i ∈ tours v t
    · rcases hex with ⟨v₀, hv₀⟩
      have huniq : ∀ v : V, i ∈ tours v t ↔ v = v₀ := fun v ↦
        ⟨fun hv ↦ by by_contra hne; exact hdisj t v v₀ hne hv hv₀, fun hv ↦ hv ▸ hv₀⟩
      calc
        ∑ v : V, (if i ∈ tours v t then (1 : ℝ) else 0)
          = ∑ v : V, (if v = v₀ then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun v _ ↦ by simp [huniq v]
        _ ≤ 1 := by simp
    · push Not at hex
      exact (Finset.sum_eq_zero fun v _ ↦ by simp [hex v]).trans_le zero_le_one
  rw [isNonSplitFeasibleMILP_iff, isFeasibleMILP_iff]
  exact ⟨⟨hOut, hCons, hVehCap, hCustFlow, hInvBal, hStor, hBin, hNonneg⟩, hNonSplit⟩

/-- Fixed fleet dispatch cost of the decoded MILP solution equals the sum of fixed dispatch costs
over all non-empty vehicle tours. -/
theorem fixedFleetCost_decodedMMIRPSolution [Fintype I] [DecidableEq I] [Fintype V]
    (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (tours : V → Fin (H + 1) → List I) :
    fixedFleetCost inst (decodedMMIRPSolution inst A hA tours) =
      ∑ t : Fin (H + 1), ∑ v : V, if tours v t = [] then 0 else inst.fixedCost t v := by
  rw [fixedFleetCost_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases ht : tours v t with
  | nil =>
    simp only [decodedMMIRPSolution_route, ht, tourArcs_nil, List.not_mem_nil, ↓reduceIte,
      mul_zero, Finset.sum_const_zero]
  | cons c cs =>
    have hterm : ∀ i : I,
        inst.fixedCost t v * (decodedMMIRPSolution inst A hA tours).route v t none (some i) =
          if i = c then inst.fixedCost t v else 0 := by
      intro i
      simp only [decodedMMIRPSolution_route, ht, mem_tourArcs_none_left]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp

/-- Transportation cost of the decoded MILP solution equals the sum of `tourCost` over all periods
and vehicles whenever every tour is duplicate-free. -/
theorem transportationCost_decodedMMIRPSolution [Fintype I] [DecidableEq I] [Fintype V]
    (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (tours : V → Fin (H + 1) → List I)
    (hnodup : ∀ v t, (tours v t).Nodup) :
    transportationCost inst (decodedMMIRPSolution inst A hA tours) =
      ∑ t : Fin (H + 1), ∑ v : V, tourCost inst.travelCost (tours v t) := by
  rw [transportationCost_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hswap :
      (∑ u : Option I, ∑ w : Option I, ∑ v : V,
          inst.travelCost u w * (decodedMMIRPSolution inst A hA tours).route v t u w) =
        ∑ v : V, ∑ u : Option I, ∑ w : Option I,
          inst.travelCost u w * (decodedMMIRPSolution inst A hA tours).route v t u w := by
    trans ∑ u : Option I, ∑ v : V, ∑ w : Option I,
        inst.travelCost u w * (decodedMMIRPSolution inst A hA tours).route v t u w
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have harcs : (tourArcs (tours v t)).Nodup := tourArcs_nodup (hnodup v t)
  calc
    ∑ u : Option I, ∑ w : Option I,
        inst.travelCost u w * (decodedMMIRPSolution inst A hA tours).route v t u w
      = ∑ u : Option I, ∑ w : Option I,
          if (u, w) ∈ tourArcs (tours v t) then inst.travelCost u w else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [decodedMMIRPSolution_route]
          split_ifs <;> simp
    _ = ∑ e : Option I × Option I,
          if e ∈ tourArcs (tours v t) then inst.travelCost e.1 e.2 else 0 :=
          (Fintype.sum_prod_type
            (fun e : Option I × Option I ↦
              if e ∈ tourArcs (tours v t) then inst.travelCost e.1 e.2 else 0)).symm
    _ = ((tourArcs (tours v t)).map (fun e ↦ inst.travelCost e.1 e.2)).sum := by
          convert sum_list_nodup_eq harcs (fun e ↦ inst.travelCost e.1 e.2)
    _ = tourCost inst.travelCost (tours v t) := (tourCost_apply inst.travelCost (tours v t)).symm

/-- Inventory holding cost of the decoded MILP solution equals the holding-duration sum over all
customers, demand periods, and products. -/
theorem inventoryHoldingCost_decodedMMIRPSolution [Fintype I] [DecidableEq I] [Fintype P]
    (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (tours : V → Fin (H + 1) → List I) :
    inventoryHoldingCost inst (decodedMMIRPSolution inst A hA tours) =
      ∑ i : I, ∑ u : Fin (H + 1),
        ((u : ℕ) - (lastServicePeriod A hA i u : ℕ) : ℝ) *
          ∑ p : P, inst.holdingCost i p * inst.demand i u p := by
  rw [inventoryHoldingCost_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [decodedMMIRPSolution_inventory]
  exact sum_holdingCost_decodedInventory_eq inst A hA i

/-- Total MILP objective of the decoded solution decomposes into fixed vehicle dispatch cost,
tour travel cost, and holding-duration inventory cost. -/
theorem mmirpObjective_decodedMMIRPSolution [Fintype I] [DecidableEq I] [Fintype P] [Fintype V]
    (inst : MMIRPInstance I P V (H + 1)) (A : Chromosome I (H + 1))
    (hA : IsFirstPeriodServed A) (tours : V → Fin (H + 1) → List I)
    (hnodup : ∀ v t, (tours v t).Nodup) :
    mmirpObjective inst (decodedMMIRPSolution inst A hA tours) =
      (∑ t : Fin (H + 1), ∑ v : V, if tours v t = [] then 0 else inst.fixedCost t v) +
        (∑ t : Fin (H + 1), ∑ v : V, tourCost inst.travelCost (tours v t)) +
        ∑ i : I, ∑ u : Fin (H + 1),
          ((u : ℕ) - (lastServicePeriod A hA i u : ℕ) : ℝ) *
            ∑ p : P, inst.holdingCost i p * inst.demand i u p := by
  rw [mmirpObjective_apply, fixedFleetCost_decodedMMIRPSolution,
    transportationCost_decodedMMIRPSolution inst A hA tours hnodup,
    inventoryHoldingCost_decodedMMIRPSolution]

end TourToMILPLifting

/-! ### Explanatory example verification and joint non-vacuity witness -/

section ExplanatoryExample

/-- Four-customer, four-period binary delivery-schedule chromosome for `explanatoryExampleInst`. -/
def explanatoryExampleChromosome : Chromosome (Fin 4) 4 :=
  ![ ![true, false, true, true],
     ![true, true, false, true],
     ![true, true, false, false],
     ![true, false, true, false] ]

@[simp, grind =] lemma explanatoryExampleChromosome_zero :
    explanatoryExampleChromosome 0 = ![true, false, true, true] := rfl
@[simp, grind =] lemma explanatoryExampleChromosome_one :
    explanatoryExampleChromosome 1 = ![true, true, false, true] := rfl
@[simp, grind =] lemma explanatoryExampleChromosome_two :
    explanatoryExampleChromosome 2 = ![true, true, false, false] := rfl
@[simp, grind =] lemma explanatoryExampleChromosome_three :
    explanatoryExampleChromosome 3 = ![true, false, true, false] := rfl

private lemma forall_fin_three_succ {P : Fin (3 + 1) → Prop} :
    (∀ i : Fin (3 + 1), P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The explanatory example chromosome schedules a delivery for every customer in period `0`. -/
theorem isFirstPeriodServed_explanatoryExampleChromosome :
    IsFirstPeriodServed explanatoryExampleChromosome := by
  rw [isFirstPeriodServed_iff, forall_fin_three_succ]
  refine ⟨rfl, rfl, rfl, rfl⟩

private lemma lsp_eq (i t s : Fin 4) (hst : s ≤ t)
    (hserv : explanatoryExampleChromosome i s = true)
    (hmax : ∀ u : Fin 4, s < u → u ≤ t → explanatoryExampleChromosome i u = false) :
    lastServicePeriod explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome i t = s := by
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_)
    (le_lastServicePeriod_of_served _ i hst hserv)
  have h1 := served_lastServicePeriod isFirstPeriodServed_explanatoryExampleChromosome i t
  have h2 := lastServicePeriod_le isFirstPeriodServed_explanatoryExampleChromosome i t
  rw [hmax _ hlt h2] at h1
  cases h1

private lemma lastServicePeriod_explanatoryExample (i t : Fin 4) :
    lastServicePeriod explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome i t =
      match i, t with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 3
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 2 | 3, 3 => 2 := by
  revert i t
  simp only [forall_fin_three_succ]
  refine
    ⟨⟨lsp_eq 0 0 0 (by decide) (by decide) (by decide),
      lsp_eq 0 1 0 (by decide) (by decide) (by decide),
      lsp_eq 0 2 2 (by decide) (by decide) (by decide),
      lsp_eq 0 3 3 (by decide) (by decide) (by decide)⟩,
     ⟨lsp_eq 1 0 0 (by decide) (by decide) (by decide),
      lsp_eq 1 1 1 (by decide) (by decide) (by decide),
      lsp_eq 1 2 1 (by decide) (by decide) (by decide),
      lsp_eq 1 3 3 (by decide) (by decide) (by decide)⟩,
     ⟨lsp_eq 2 0 0 (by decide) (by decide) (by decide),
      lsp_eq 2 1 1 (by decide) (by decide) (by decide),
      lsp_eq 2 2 1 (by decide) (by decide) (by decide),
      lsp_eq 2 3 1 (by decide) (by decide) (by decide)⟩,
     ⟨lsp_eq 3 0 0 (by decide) (by decide) (by decide),
      lsp_eq 3 1 0 (by decide) (by decide) (by decide),
      lsp_eq 3 2 2 (by decide) (by decide) (by decide),
      lsp_eq 3 3 2 (by decide) (by decide) (by decide)⟩⟩

private lemma sum_fin_three_succ (f : Fin 4 → ℝ) :
    (∑ x : Fin (3 + 1), f x) = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private lemma vec2_0 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl

private lemma decodedDelivery_explanatoryExample_cust0 :
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 0 0 = 25 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 0 1 = 32) ∧
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 2 0 = 15 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 2 1 = 10) ∧
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 3 0 = 18 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 3 1 = 8) := by
  simp only [decodedDelivery_apply, Finset.sum_filter, sum_fin_three_succ,
    lastServicePeriod_explanatoryExample, explanatoryExampleInst_demand,
    explanatoryExampleDemand_zero, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1]
  norm_num

private lemma decodedDelivery_explanatoryExample_cust1 :
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 1 0 0 = 12 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 1 0 1 = 8) ∧
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 1 1 0 = 24 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 1 1 1 = 15) ∧
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 1 3 0 = 16 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 1 3 1 = 7) := by
  simp only [decodedDelivery_apply, Finset.sum_filter, sum_fin_three_succ,
    lastServicePeriod_explanatoryExample, explanatoryExampleInst_demand,
    explanatoryExampleDemand_one, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1]
  norm_num

private lemma decodedDelivery_explanatoryExample_cust2 :
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 2 0 0 = 20 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 2 0 1 = 15) ∧
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 2 1 0 = 57 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 2 1 1 = 65) := by
  simp only [decodedDelivery_apply, Finset.sum_filter, sum_fin_three_succ,
    lastServicePeriod_explanatoryExample, explanatoryExampleInst_demand,
    explanatoryExampleDemand_two, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1]
  norm_num

private lemma decodedDelivery_explanatoryExample_cust3 :
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 3 0 0 = 36 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 3 0 1 = 22) ∧
    (decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 3 2 0 = 29 ∧
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 3 2 1 = 19) := by
  simp only [decodedDelivery_apply, Finset.sum_filter, sum_fin_three_succ,
    lastServicePeriod_explanatoryExample, explanatoryExampleInst_demand,
    explanatoryExampleDemand_three, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1]
  norm_num

/-- Period-`0` product-`0` decoded delivery to customer `0` equals `22 + 3 = 25`. -/
theorem decodedDelivery_explanatoryExample_cust0_prod0 :
    decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome 0 0 0 = 25 :=
  decodedDelivery_explanatoryExample_cust0.1.1

/-- Period-`0` product-`1` decoded delivery to customer `0` equals `6 + 26 = 32`. -/
theorem decodedDelivery_explanatoryExample_cust0_prod1 :
    decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome 0 0 1 = 32 :=
  decodedDelivery_explanatoryExample_cust0.1.2

/-- Period-`0` weighted product-`0` shipment for customer `0` equals `1 * 25 = 25`. -/
theorem weightedDelivery_explanatoryExample_cust0_prod0 :
    explanatoryExampleInst.prodWeight 0 *
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 0 0 = 25 := by
  rw [decodedDelivery_explanatoryExample_cust0_prod0]
  simp only [explanatoryExampleInst_prodWeight, vec2_0]
  norm_num

/-- Period-`0` weighted product-`1` shipment for customer `0` equals `2 * 32 = 64`. -/
theorem weightedDelivery_explanatoryExample_cust0_prod1 :
    explanatoryExampleInst.prodWeight 1 *
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 0 1 = 64 := by
  rw [decodedDelivery_explanatoryExample_cust0_prod1]
  simp only [explanatoryExampleInst_prodWeight, vec2_1]
  norm_num

/-- Period-`0` weighted shipment quantity for customer `0` equals `1 * 25 + 2 * 32 = 89`. -/
theorem weightedDelivery_explanatoryExample_cust0 :
    ∑ p : Fin 2, explanatoryExampleInst.prodWeight p *
      decodedDelivery explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 0 0 p = 89 := by
  rw [Fin.sum_univ_two, weightedDelivery_explanatoryExample_cust0_prod0,
    weightedDelivery_explanatoryExample_cust0_prod1]
  norm_num

/-- Total holding cost for customer `2` across the four-period horizon equals
`1 * (27 + 39) + 2 * (12 + 12) = 114`. -/
theorem holdingCost_explanatoryExample_cust2 :
    ∑ t : Fin 4, ∑ p : Fin 2, explanatoryExampleInst.holdingCost 2 p *
      decodedInventory explanatoryExampleInst explanatoryExampleChromosome
        isFirstPeriodServed_explanatoryExampleChromosome 2 t.succ p = 114 := by
  rw [sum_holdingCost_decodedInventory_eq, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, lastServicePeriod_explanatoryExample,
    explanatoryExampleInst_holdingCost, explanatoryExampleInst_demand,
    explanatoryExampleDemand_two, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1]
  norm_num

/-- The explanatory example chromosome satisfies customer storage capacity in all periods. -/
theorem isChromosomeStorageFeasible_explanatoryExampleChromosome :
    IsChromosomeStorageFeasible explanatoryExampleInst explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome := by
  rw [isChromosomeStorageFeasible_iff_served_periods _ _ _
    isWellPosed_explanatoryExampleInst.prodWeight_nonneg
    isWellPosed_explanatoryExampleInst.demand_nonneg]
  simp only [forall_fin_three_succ, Fin.sum_univ_two,
    explanatoryExampleInst_prodWeight, explanatoryExampleInst_demand,
    explanatoryExampleInst_storageCap, explanatoryExampleDemand_zero,
    explanatoryExampleDemand_one, explanatoryExampleDemand_two, explanatoryExampleDemand_three,
    explanatoryExampleChromosome_zero, explanatoryExampleChromosome_one,
    explanatoryExampleChromosome_two, explanatoryExampleChromosome_three,
    vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1,
    Bool.false_eq_true, IsEmpty.forall_iff, forall_const, true_and, and_true,
    decodedDelivery_explanatoryExample_cust0.1.1, decodedDelivery_explanatoryExample_cust0.1.2,
    decodedDelivery_explanatoryExample_cust0.2.1.1, decodedDelivery_explanatoryExample_cust0.2.1.2,
    decodedDelivery_explanatoryExample_cust0.2.2.1, decodedDelivery_explanatoryExample_cust0.2.2.2,
    decodedDelivery_explanatoryExample_cust1.1.1, decodedDelivery_explanatoryExample_cust1.1.2,
    decodedDelivery_explanatoryExample_cust1.2.1.1, decodedDelivery_explanatoryExample_cust1.2.1.2,
    decodedDelivery_explanatoryExample_cust1.2.2.1, decodedDelivery_explanatoryExample_cust1.2.2.2,
    decodedDelivery_explanatoryExample_cust2.1.1, decodedDelivery_explanatoryExample_cust2.1.2,
    decodedDelivery_explanatoryExample_cust2.2.1, decodedDelivery_explanatoryExample_cust2.2.2,
    decodedDelivery_explanatoryExample_cust3.1.1, decodedDelivery_explanatoryExample_cust3.1.2,
    decodedDelivery_explanatoryExample_cust3.2.1, decodedDelivery_explanatoryExample_cust3.2.2]
  norm_num

/-- Explicit vehicle tour schedule covering the served customers of `explanatoryExampleChromosome`
across the two vehicles and four periods. -/
def explanatoryExampleTours : Fin 2 → Fin 4 → List (Fin 4)
  | 0 => ![ [0, 1], [1], [0, 3], [] ]
  | 1 => ![ [2, 3], [2], [], [0, 1] ]

@[simp, grind =] lemma explanatoryExampleTours_zero :
    explanatoryExampleTours 0 = ![ [0, 1], [1], [0, 3], [] ] := rfl
@[simp, grind =] lemma explanatoryExampleTours_one :
    explanatoryExampleTours 1 = ![ [2, 3], [2], [], [0, 1] ] := rfl

private lemma disjoint_fin4 {l₁ l₂ : List (Fin 4)}
    (h : ∀ a : Fin 4, a ∈ l₁ → a ∉ l₂) : List.Disjoint l₁ l₂ := h

/-- `explanatoryExampleTours` is an admissible vehicle tour schedule for
`explanatoryExampleChromosome` on `explanatoryExampleInst`. -/
theorem isAdmissibleTourSchedule_explanatoryExampleTours :
    IsAdmissibleTourSchedule explanatoryExampleInst explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome explanatoryExampleTours := by
  rw [isAdmissibleTourSchedule_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, forall_fin_three_succ]
    refine ⟨⟨by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide⟩⟩
  · simp only [forall_fin_three_succ, Fin.forall_fin_two, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, true_and, and_true, explanatoryExampleTours_zero,
      explanatoryExampleTours_one, vec4_0, vec4_1, vec4_2, vec4_3]
    refine ⟨⟨fun _ ↦ disjoint_fin4 (by decide), fun _ ↦ disjoint_fin4 (by decide)⟩,
      ⟨fun _ ↦ disjoint_fin4 (by decide), fun _ ↦ disjoint_fin4 (by decide)⟩,
      ⟨fun _ ↦ disjoint_fin4 (by decide), fun _ ↦ disjoint_fin4 (by decide)⟩,
      ⟨fun _ ↦ disjoint_fin4 (by decide), fun _ ↦ disjoint_fin4 (by decide)⟩⟩
  · intro i t
    fin_cases i <;> fin_cases t <;> decide
  · simp only [Fin.forall_fin_two, forall_fin_three_succ, explanatoryExampleTours_zero,
      explanatoryExampleTours_one, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.sum_univ_two, explanatoryExampleInst_prodWeight, explanatoryExampleInst_vehicleCap,
      decodedDelivery_explanatoryExample_cust0.1.1, decodedDelivery_explanatoryExample_cust0.1.2,
      decodedDelivery_explanatoryExample_cust0.2.1.1,
      decodedDelivery_explanatoryExample_cust0.2.1.2,
      decodedDelivery_explanatoryExample_cust0.2.2.1,
      decodedDelivery_explanatoryExample_cust0.2.2.2,
      decodedDelivery_explanatoryExample_cust1.1.1, decodedDelivery_explanatoryExample_cust1.1.2,
      decodedDelivery_explanatoryExample_cust1.2.1.1,
      decodedDelivery_explanatoryExample_cust1.2.1.2,
      decodedDelivery_explanatoryExample_cust1.2.2.1,
      decodedDelivery_explanatoryExample_cust1.2.2.2,
      decodedDelivery_explanatoryExample_cust2.1.1, decodedDelivery_explanatoryExample_cust2.1.2,
      decodedDelivery_explanatoryExample_cust2.2.1, decodedDelivery_explanatoryExample_cust2.2.2,
      decodedDelivery_explanatoryExample_cust3.1.1, decodedDelivery_explanatoryExample_cust3.1.2,
      decodedDelivery_explanatoryExample_cust3.2.1, decodedDelivery_explanatoryExample_cust3.2.2]
    norm_num

/-- Concrete non-vacuity witness showing that `explanatoryExampleInst` admits a non-split
MILP-feasible solution via `decodedMMIRPSolution`. -/
theorem exists_isNonSplitFeasibleMILP_explanatoryExampleInst :
    ∃ sol, IsNonSplitFeasibleMILP explanatoryExampleInst sol :=
  ⟨decodedMMIRPSolution explanatoryExampleInst explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome explanatoryExampleTours,
    isNonSplitFeasibleMILP_decodedMMIRPSolution explanatoryExampleInst
      isWellPosed_explanatoryExampleInst
      (fun i p ↦ explanatoryExampleInst_initInventory i p)
      explanatoryExampleChromosome
      isFirstPeriodServed_explanatoryExampleChromosome
      isChromosomeStorageFeasible_explanatoryExampleChromosome
      explanatoryExampleTours
      isAdmissibleTourSchedule_explanatoryExampleTours⟩

end ExplanatoryExample

end Papers.arxiv_2104_09031
