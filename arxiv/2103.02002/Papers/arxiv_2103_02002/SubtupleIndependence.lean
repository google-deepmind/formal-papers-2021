module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Baudot, "On Information Links",
   arXiv:2103.02002 (v3), https://arxiv.org/abs/2103.02002, DOI:
   https://doi.org/10.1007/978-3-030-80209-7_68. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02002.ConditionalInformation
public import Papers.arxiv_2103_02002.KirkwoodSuperposition

/-!
# Subtuple (k-1)-Wise Independence and Combinatorial Reduction

Formalization of subtuple ($(k-1)$-wise) independence on finite product spaces, its canonical
bridges to vanishing proper-subset total correlation and `ProbabilityTheory.iIndepFun`, the
vanishing of proper-subset total correlation, co-information, and interaction information, and the
combinatorial reduction formulas for $J_k$ and $I_k$ from Section 3 (*Information $k$-links*) of
Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».IsSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_def`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_iff`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_iff_forall_card_gt_one_lt`: $(k-1)$-wise
  independence of a joint weight function `p : (ι → α) → ℝ` on all proper coordinate subsets
  `S ≠ Finset.univ` and its equivalence with $j$-independence on $j$-element subsets for
  $1 < j < k$.
- `Papers.«arxiv-2103.02002».isSubtupleIndependent_iff_forall_totalCorrelationBits_eq_zero`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_map_iff_forall_iIndepFun`: characterizations of
  subtuple independence via vanishing proper-subset `totalCorrelationBits` and via
  `ProbabilityTheory.iIndepFun` of all proper coordinate subfamilies.
- `Papers.«arxiv-2103.02002».IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent`
  and
  `Papers.«arxiv-2103.02002».IsProbDist.subsetTotalCorrelationBits_eq_zero_of_isSubtupleIndependent`
  — additivity of proper-subset entropy and vanishing of proper-subset total correlation under
  subtuple independence.
- `Papers.«arxiv-2103.02002».IsProbDist.subsetMutualInfoBits_eq_zero_of_isSubtupleIndependent`
  and
  `Papers.«arxiv-2103.02002».IsProbDist.subsetInteractionInfoBits_eq_zero_of_isSubtupleIndependent`
  — vanishing of proper-subset co-information and interaction information under subtuple
  independence.
- `Papers.«arxiv-2103.02002».IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».IsProbDist.mutualInfoBits_eq_of_isSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».IsProbDist.interactionInfoBits_eq_sub_erase_sub_singleton`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits_insert`: combinatorial reductions of
  `interactionInfoBits` and `mutualInfoBits` when `2 ≤ Fintype.card ι`, and the conditional
  interaction information chain rule.
- `IsProbDist.mutualInfoBits_eq_alternating_binomial_of_isSubtupleIndependent`:
  alternating binomial expansion of `mutualInfoBits` for maximally entropic subtuple-independent
  variables.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 1 (line 50): conditional interaction information chain rule
  `subsetInteractionInfoBits_insert`.
- Section 3 (lines 140–199):
  - Subtuple $(k-1)$-wise independence, $j$-uplet characterization (Theorem 3.3, line 188), and
    vanishing of proper-subset total correlation, co-information, and interaction information:
    `IsSubtupleIndependent`, `isSubtupleIndependent_def`, `isSubtupleIndependent_iff`,
    `isSubtupleIndependent_iff_forall_card_gt_one_lt`,
    `isSubtupleIndependent_iff_forall_totalCorrelationBits_eq_zero`,
    `isSubtupleIndependent_map_iff_forall_iIndepFun`,
    `IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent`,
    `IsProbDist.subsetTotalCorrelationBits_eq_zero_of_isSubtupleIndependent`,
    `IsProbDist.subsetMutualInfoBits_eq_zero_of_isSubtupleIndependent`,
    `IsProbDist.subsetInteractionInfoBits_eq_zero_of_isSubtupleIndependent`.
  - Combinatorial reductions and alternating binomial expansion (lines 141, 192–193):
    `IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent`,
    `IsProbDist.mutualInfoBits_eq_of_isSubtupleIndependent`,
    `IsProbDist.interactionInfoBits_eq_sub_erase_sub_singleton`,
    `IsProbDist.mutualInfoBits_eq_alternating_binomial_of_isSubtupleIndependent`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section SubtupleIndependence

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

private lemma erase_ne_univ (i : ι) : (Finset.univ.erase i : Finset ι) ≠ Finset.univ :=
  fun h ↦ (Finset.notMem_erase i Finset.univ) (h.symm ▸ Finset.mem_univ i)

/-- A weight function `p : (ι → α) → ℝ` is *subtuple-independent* ($(k-1)$-wise independent when
$|\iota| = k$) if for every proper subset `S ≠ Finset.univ`, `marginalProb p S` factors as the
product of the singleton marginals `marginalProb p {i.1}`. -/
@[expose] def IsSubtupleIndependent (p : (ι → α) → ℝ) : Prop :=
  ∀ S : Finset ι, S ≠ Finset.univ → ∀ xS : (S → α),
    marginalProb p S xS = ∏ i : S, marginalProb p {i.1} (fun _ ↦ xS i)

/-- Definitional unfolding of `IsSubtupleIndependent`. -/
lemma isSubtupleIndependent_def (p : (ι → α) → ℝ) :
    IsSubtupleIndependent p =
      (∀ S : Finset ι, S ≠ Finset.univ → ∀ xS : (S → α),
        marginalProb p S xS = ∏ i : S, marginalProb p {i.1} (fun _ ↦ xS i)) := rfl

/-- Equivalence characterization of `IsSubtupleIndependent`. -/
@[simp, grind =]
lemma isSubtupleIndependent_iff {p : (ι → α) → ℝ} :
    IsSubtupleIndependent p ↔
      ∀ S : Finset ι, S ≠ Finset.univ → ∀ xS : (S → α),
        marginalProb p S xS = ∏ i : S, marginalProb p {i.1} (fun _ ↦ xS i) := Iff.rfl

/-- **Equivalence with $j$-independent $j$-uplets for all $1 < j < k$** (`paper1_GSI2021.tex`,
Theorem 3.3, line 188): for any `hp : IsProbDist p`, `IsSubtupleIndependent p` holds if and only
if every coordinate subset `S` with `1 < S.card` and `S.card < Fintype.card ι` factors as the
product of its singleton marginals. -/
theorem isSubtupleIndependent_iff_forall_card_gt_one_lt {p : (ι → α) → ℝ}
    (hp : IsProbDist p) :
    IsSubtupleIndependent p ↔
      ∀ S : Finset ι, 1 < S.card → S.card < Fintype.card ι → ∀ xS : (S → α),
        marginalProb p S xS = ∏ i : S, marginalProb p {i.1} (fun _ ↦ xS i) := by
  constructor
  · intro hind S _ hSlt xS
    have hSuniv : S ≠ Finset.univ := fun hEq ↦ by
      rw [hEq, Finset.card_univ] at hSlt
      exact lt_irrefl _ hSlt
    exact hind S hSuniv xS
  · intro hall S hSuniv xS
    have hSlt : S.card < Fintype.card ι :=
      lt_of_le_of_ne (Finset.card_le_univ S) fun hEq ↦ hSuniv (Finset.eq_univ_of_card S hEq)
    rcases Nat.lt_trichotomy S.card 1 with hlt1 | heq1 | hgt1
    · have hcard0 : S.card = 0 := Nat.lt_one_iff.mp hlt1
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hcard0
      subst hSempty
      rw [marginalProb_empty, hp.sum_eq_one, Fintype.prod_empty]
    · rcases Finset.card_eq_one.mp heq1 with ⟨a, rfl⟩
      rw [Fintype.prod_subsingleton (fun i : ({a} : Finset ι) ↦
          marginalProb p {i.1} (fun _ ↦ xS i)) ⟨a, Finset.mem_singleton_self a⟩]
      congr 1
      ext ⟨j, hj⟩
      obtain rfl := Finset.mem_singleton.mp hj
      rfl
    · exact hall S hgt1 hSlt xS

private lemma singleton_marginal_eq_marginal_of_subset {p : (ι → α) → ℝ} {S : Finset ι}
    (i : S) (xS : S → α) :
    marginalProb (marginalProb p S) {i} (Finset.restrict {i} xS) =
      marginalProb p {i.1} (fun _ ↦ xS i) := by
  rw [marginalProb_def, marginalProb_def]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : ι → α ↦ ({i.1} : Finset ι).restrict x =
      (fun _ ↦ xS i)), S.restrict x ∈ Finset.univ.filter (fun yS : S → α ↦
      ({i} : Finset S).restrict yS = ({i} : Finset S).restrict xS) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext ⟨j, hj⟩
    have hji : j = i := Finset.mem_singleton.mp hj
    dsimp [Finset.restrict]
    rw [hji]
    exact congrFun (Finset.mem_filter.mp hx).2 ⟨i.1, Finset.mem_singleton_self i.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps p]
  refine Finset.sum_congr rfl fun yS hyS ↦ ?_
  rw [marginalProb_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hxS
    refine ⟨?_, hxS⟩
    ext ⟨j, hj⟩
    have hji : j = i.1 := Finset.mem_singleton.mp hj
    dsimp [Finset.restrict]
    rw [hji]
    have hyi : yS i = xS i :=
      congrFun (Finset.mem_filter.mp hyS).2 ⟨i, Finset.mem_singleton_self i⟩
    have hxi : x i.1 = yS i := congrFun hxS i
    exact hxi.trans hyi
  · rintro ⟨_, hxS⟩
    exact hxS

/-- **Characterization of subtuple independence via vanishing total correlation on all proper
coordinate subsets**: for any `hp : IsProbDist p`, `IsSubtupleIndependent p` holds if and only if
`totalCorrelationBits (marginalProb p S) = 0` for every proper subset `S ≠ Finset.univ`. -/
theorem isSubtupleIndependent_iff_forall_totalCorrelationBits_eq_zero {p : (ι → α) → ℝ}
    (hp : IsProbDist p) :
    IsSubtupleIndependent p ↔
      ∀ S : Finset ι, S ≠ Finset.univ → totalCorrelationBits (marginalProb p S) = 0 := by
  constructor
  · intro hind S hS
    rw [totalCorrelationBits_eq_zero_iff (isProbDist_marginalProb hp S)]
    intro xS
    rw [hind S hS xS]
    exact Finset.prod_congr rfl fun i _ ↦ (singleton_marginal_eq_marginal_of_subset i xS).symm
  · intro hall S hS xS
    have hfact :=
      (totalCorrelationBits_eq_zero_iff (isProbDist_marginalProb hp S)).mp (hall S hS) xS
    rw [hfact]
    exact Finset.prod_congr rfl fun i _ ↦ singleton_marginal_eq_marginal_of_subset i xS

/-- **Measure-theoretic characterization via `ProbabilityTheory.iIndepFun`**:
for a.e.-measurable random variables `Y : ι → Ω → α` on a probability space `(Ω, P)`, their joint
pushforward distribution is subtuple-independent iff every proper subfamily `fun i : S ↦ Y i.1`
(`S ≠ Finset.univ`) is mutually independent under `P`. -/
theorem isSubtupleIndependent_map_iff_forall_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Y : ι → Ω → α} (hY : ∀ i, AEMeasurable (Y i) P) :
    IsSubtupleIndependent (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) ↔
      ∀ S : Finset ι, S ≠ Finset.univ → iIndepFun (fun i : S ↦ Y i.1) P := by
  have hYpi : AEMeasurable (fun ω i ↦ Y i ω) P := AEMeasurable.of_eval hY
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff hYpi).mpr inferInstance
  have hp : IsProbDist (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) :=
    isProbDist_measureReal (P.map fun ω i ↦ Y i ω)
  rw [isSubtupleIndependent_iff_forall_totalCorrelationBits_eq_zero hp]
  refine forall₂_congr fun S _ ↦ ?_
  have hSmeas : Measurable (S.restrict : (ι → α) → (S → α)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hY' := hYpi.measurable_mk
  have hmap : (P.map fun ω i ↦ Y i ω).map S.restrict = P.map fun ω (i : S) ↦ Y i.1 ω := by
    have hae1 : (fun ω i ↦ Y i ω) =ᵐ[P] hYpi.mk (fun ω i ↦ Y i ω) := hYpi.ae_eq_mk
    have hae2 : (fun ω (i : S) ↦ Y i.1 ω) =ᵐ[P] S.restrict ∘ hYpi.mk (fun ω i ↦ Y i ω) :=
      hae1.mono fun ω hω ↦ by ext i; exact congrFun hω i.1
    rw [Measure.map_congr hae1, Measure.map_map hSmeas hY', ← Measure.map_congr hae2]
  have hmarg : marginalProb (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) S =
      fun xS ↦ (P.map fun ω (i : S) ↦ Y i.1 ω).real {xS} := by
    ext xS; rw [marginalProb_measureReal, hmap]
  rw [hmarg, totalCorrelationBits_map_eq_zero_iff_iIndepFun fun i : S ↦ hY i.1]

/-- Under `IsProbDist p` and `IsSubtupleIndependent p`, the subset entropy of any proper coordinate
subset `S ≠ Finset.univ` is the sum of the singleton entropies over `i ∈ S`. -/
theorem IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    {S : Finset ι} (hS : S ≠ Finset.univ) :
    subsetEntropyBits p S = ∑ i ∈ S, subsetEntropyBits p {i} := by
  simp_rw [subsetEntropyBits_eq_infoConst_sum_full, ← Finset.mul_sum, Finset.sum_comm (s := S)]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    have hmarg_ne : ∀ i : ι, marginalProb p {i} (Finset.restrict {i} x) ≠ 0 :=
      fun i ↦ (marginalProb_pos_of_pos hp.nonneg hp_pos {i}).1.ne'
    have hprod : marginalProb p S (S.restrict x) =
        ∏ i ∈ S, marginalProb p {i} (Finset.restrict {i} x) := by
      rw [hind S hS (S.restrict x)]
      have hcongr : (∏ i : S, marginalProb p {i.1} (fun _ ↦ S.restrict x i)) =
          ∏ i : S, marginalProb p {i.1} (Finset.restrict {i.1} x) :=
        Finset.prod_congr rfl fun i _ ↦
          congrArg (marginalProb p {i.1})
            (funext fun ⟨j, hj⟩ ↦ congrArg x (Finset.mem_singleton.mp hj).symm)
      rw [hcongr]
      exact Finset.prod_coe_sort S (fun i ↦ marginalProb p {i} (Finset.restrict {i} x))
    rw [hprod, Real.log_prod fun i _ ↦ hmarg_ne i, Finset.mul_sum]

/-- Under `IsProbDist p` and `IsSubtupleIndependent p`, the total correlation of any proper
coordinate subset `S ≠ Finset.univ` vanishes. -/
theorem IsProbDist.subsetTotalCorrelationBits_eq_zero_of_isSubtupleIndependent
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    {S : Finset ι} (hS : S ≠ Finset.univ) :
    subsetTotalCorrelationBits p S = 0 := by
  rw [subsetTotalCorrelationBits_def,
    IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent hp hind hS, sub_self]

omit [Fintype ι] [DecidableEq ι] in
private lemma sum_powerset_neg_one_pow_card_eq_zero {U : Finset ι} (hU : U ≠ ∅) :
    (∑ W ∈ U.powerset, (-1 : ℝ) ^ W.card) = 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => exact False.elim (hU rfl)
  | @insert a V haV _ =>
    rw [Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun W hW himg ↦ by
        rcases Finset.mem_image.mp himg with ⟨Y, _, rfl⟩
        exact haV (Finset.mem_powerset.mp hW (Finset.mem_insert_self a Y))),
      Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ hEq ↦ by
        have h1 : a ∉ Y₁ := fun h ↦ haV (Finset.mem_powerset.mp hY₁ h)
        have h2 : a ∉ Y₂ := fun h ↦ haV (Finset.mem_powerset.mp hY₂ h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) hEq)]
    have hneg : (∑ x ∈ V.powerset, (-1 : ℝ) ^ (insert a x).card) =
        -(∑ x ∈ V.powerset, (-1 : ℝ) ^ x.card) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hax : a ∉ x := fun h ↦ haV (Finset.mem_powerset.mp hx h)
      rw [Finset.card_insert_of_notMem hax, pow_succ, mul_neg_one]
    rw [hneg, add_neg_cancel]

omit [Fintype ι] in
private lemma sum_powerset_erase_empty_neg_one_pow_mul_sum (f : ι → ℝ) {T : Finset ι}
    (hT : 1 < T.card) :
    (∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * ∑ i ∈ S, f i) = 0 := by
  have hrewrite : ∀ S ∈ T.powerset.erase ∅,
      (-1 : ℝ) ^ (S.card - 1) * (∑ i ∈ S, f i) =
        ∑ i ∈ T, if i ∈ S then (-1 : ℝ) ^ (S.card - 1) * f i else 0 := by
    intro S hS; have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    rw [Finset.mul_sum,
      ← Finset.sum_subset hST (fun i _ hiS ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hiS h))]
    exact Finset.sum_congr rfl fun i hiS ↦ (ite_eq_left_iff.mpr fun h ↦ False.elim (h hiS)).symm
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hiT ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hbij : (∑ S ∈ T.powerset.erase ∅ with i ∈ S, (-1 : ℝ) ^ (S.card - 1)) =
      ∑ W ∈ (T.erase i).powerset, (-1 : ℝ) ^ W.card := by
    refine Finset.sum_bij' (fun S _ ↦ S.erase i) (fun W _ ↦ insert i W) ?_ ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase i
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1))
    · intro W hW
      have hWT : W ⊆ T := (Finset.mem_powerset.mp hW).trans (Finset.erase_subset i T)
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.insert_ne_empty i W,
        Finset.mem_powerset.mpr (Finset.insert_subset hiT hWT)⟩, Finset.mem_insert_self i W⟩
    · intro S hS; exact Finset.insert_erase (Finset.mem_filter.mp hS).2
    · intro W hW
      have hiW : i ∉ W := fun h ↦ (Finset.notMem_erase i T) (Finset.mem_powerset.mp hW h)
      exact Finset.erase_insert hiW
    · intro S hS; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2]
  have herase_ne : T.erase i ≠ ∅ := by
    intro h0; have hcard := Finset.card_erase_of_mem hiT; rw [h0, Finset.card_empty] at hcard; omega
  rw [hbij, sum_powerset_neg_one_pow_card_eq_zero herase_ne, zero_mul]

/-- Under `IsProbDist p` and `IsSubtupleIndependent p`, `subsetMutualInfoBits p T = 0` for every
proper coordinate subset `T ≠ Finset.univ` with `1 < T.card`. -/
theorem IsProbDist.subsetMutualInfoBits_eq_zero_of_isSubtupleIndependent
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    {T : Finset ι} (hT1 : 1 < T.card) (hTuniv : T ≠ Finset.univ) :
    subsetMutualInfoBits p T = 0 := by
  rw [subsetMutualInfoBits_def]
  have hcongr : ∀ S ∈ T.powerset.erase ∅,
      (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p S =
        (-1 : ℝ) ^ (S.card - 1) * ∑ i ∈ S, subsetEntropyBits p {i} := by
    intro S hS; have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hSuniv : S ≠ Finset.univ := fun hEq ↦
      hTuniv (Finset.eq_univ_iff_forall.mpr fun x ↦ hST (hEq ▸ Finset.mem_univ x))
    rw [IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent hp hind hSuniv]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_powerset_erase_empty_neg_one_pow_mul_sum (fun i ↦ subsetEntropyBits p {i}) hT1

/-- Under `IsProbDist p` and `IsSubtupleIndependent p`, `subsetInteractionInfoBits p T = 0` for
every proper coordinate subset `T ≠ Finset.univ` with `1 < T.card`. -/
theorem IsProbDist.subsetInteractionInfoBits_eq_zero_of_isSubtupleIndependent
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    {T : Finset ι} (hT1 : 1 < T.card) (hTuniv : T ≠ Finset.univ) :
    subsetInteractionInfoBits p T = 0 := by
  rw [subsetInteractionInfoBits_def,
    IsProbDist.subsetMutualInfoBits_eq_zero_of_isSubtupleIndependent hp hind hT1 hTuniv, mul_zero]

/-- **Combinatorial simplification of interaction information under subtuple independence**:
when `2 ≤ Fintype.card ι`, `hp : IsProbDist p`, and `hind : IsSubtupleIndependent p`,
`interactionInfoBits p = subsetEntropyBits p Finset.univ - ∑ i : ι, subsetEntropyBits p {i}`. -/
theorem IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    (hcard : 2 ≤ Fintype.card ι) :
    interactionInfoBits p =
      subsetEntropyBits p Finset.univ - ∑ i : ι, subsetEntropyBits p {i} := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdecomp := subsetEntropyBits_eq_sum_subsetInteractionInfoBits hp Finset.univ
  have huniv_mem : (Finset.univ : Finset ι) ∈ (Finset.univ : Finset ι).powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  rw [← Finset.insert_erase huniv_mem,
    Finset.sum_insert (Finset.notMem_erase Finset.univ _), ← interactionInfoBits_def] at hdecomp
  have hrest : (∑ S ∈ ((Finset.univ : Finset ι).powerset.erase ∅).erase Finset.univ,
      subsetInteractionInfoBits p S) = ∑ i : ι, subsetEntropyBits p {i} := by
    have hsub : Finset.univ.image (fun i : ι ↦ ({i} : Finset ι)) ⊆
        ((Finset.univ : Finset ι).powerset.erase ∅).erase Finset.univ := by
      intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
        ⟨Finset.singleton_ne_empty i, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩⟩
      intro hEq; have h1 := congrArg Finset.card hEq
      simp only [Finset.card_singleton, Finset.card_univ] at h1; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [subsetInteractionInfoBits_def]
    · intro S hS hnot
      have hSuniv : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hgt1 : 1 < S.card := lt_of_le_of_ne h1 fun hcard1 ↦ hnot <| by
        rcases Finset.card_eq_one.mp hcard1.symm with ⟨i, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact IsProbDist.subsetInteractionInfoBits_eq_zero_of_isSubtupleIndependent
        hp hind hgt1 hSuniv
  linarith

/-- Under `IsProbDist p`, `IsSubtupleIndependent p`, and `2 ≤ Fintype.card ι`,
`mutualInfoBits p = (-1) ^ (Fintype.card ι - 1) * (subsetEntropyBits p Finset.univ - ∑ i, H({i}))`.
-/
theorem IsProbDist.mutualInfoBits_eq_of_isSubtupleIndependent
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    (hcard : 2 ≤ Fintype.card ι) :
    mutualInfoBits p =
      (-1 : ℝ) ^ (Fintype.card ι - 1) *
        (subsetEntropyBits p Finset.univ - ∑ i : ι, subsetEntropyBits p {i}) := by
  rw [← IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent hp hind hcard,
    interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- Under `IsProbDist p`, `IsSubtupleIndependent p`, and `2 ≤ Fintype.card ι`, for every `i : ι`,
`interactionInfoBits p = (H(univ) - H(univ.erase i)) - H({i})`. -/
theorem IsProbDist.interactionInfoBits_eq_sub_erase_sub_singleton
    {p : (ι → α) → ℝ} (hp : IsProbDist p) (hind : IsSubtupleIndependent p)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    interactionInfoBits p =
      (subsetEntropyBits p Finset.univ - subsetEntropyBits p (Finset.univ.erase i)) -
        subsetEntropyBits p {i} := by
  rw [IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent hp hind hcard,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent hp hind
      (erase_ne_univ i)]
  ring

end SubtupleIndependence

section ChainRuleAndBinomialReduction

/-- **Conditional interaction information chain rule** (Section 1, line 50): for any nonempty
coordinate subset `T : Finset ι` and any coordinate `k ∉ T`,
$$J(X_{\{k\} \cup T}; p) = J(X_T \mid X_{\{k\}}; p) - J(X_T; p).$$ -/
theorem subsetInteractionInfoBits_insert {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) {T : Finset ι}
    (hT : T.Nonempty) {k : ι} (hk : k ∉ T) :
    subsetInteractionInfoBits p (insert k T) =
      condSubsetInteractionInfoBits p T {k} - subsetInteractionInfoBits p T := by
  have h1 : 1 ≤ T.card := hT.card_pos
  have hpow : (-1 : ℝ) ^ T.card = -((-1 : ℝ) ^ (T.card - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_neg_one]
  rw [subsetInteractionInfoBits_def, condSubsetInteractionInfoBits_def,
    subsetInteractionInfoBits_def, Finset.card_insert_of_notMem hk, Nat.add_sub_cancel,
    subsetMutualInfoBits_insert p hT hk, hpow]
  ring

private lemma sum_Icc_neg_one_pow_mul_choose_mul {k : ℕ} (hk : 2 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1),
      (-1 : ℝ) ^ (i - 1) * ((Nat.choose k i : ℝ) * (i : ℝ))) =
      (-1 : ℝ) ^ k * (k : ℝ) := by
  have hnat : ∀ i ∈ Finset.Icc 1 (k - 1),
      Nat.choose k i * i = k * Nat.choose (k - 1) (i - 1) := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have h1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have h2 : i = (i - 1) + 1 := (Nat.sub_add_cancel hi1).symm
    rw [h1, h2]
    exact (Nat.add_one_mul_choose_eq (k - 1) (i - 1)).symm
  have hcongr : (∑ i ∈ Finset.Icc 1 (k - 1),
      (-1 : ℝ) ^ (i - 1) * ((Nat.choose k i : ℝ) * (i : ℝ))) =
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 (k - 1),
        (-1 : ℝ) ^ (i - 1) * (Nat.choose (k - 1) (i - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmul : (Nat.choose k i : ℝ) * (i : ℝ) = (k : ℝ) * (Nat.choose (k - 1) (i - 1) : ℝ) := by
      exact_mod_cast hnat i hi
    rw [hmul]; ring
  have hIcc : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hreindex : (∑ i ∈ Finset.Icc 1 (k - 1),
      (-1 : ℝ) ^ (i - 1) * (Nat.choose (k - 1) (i - 1) : ℝ)) =
      ∑ j ∈ Finset.range (k - 1), (-1 : ℝ) ^ j * (Nat.choose (k - 1) j : ℝ) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have halt : (∑ j ∈ Finset.range (k - 1), (-1 : ℝ) ^ j * (Nat.choose (k - 1) j : ℝ)) =
      (-1 : ℝ) ^ k := by
    have hbin : (∑ j ∈ Finset.range ((k - 1) + 1),
        (-1 : ℝ) ^ j * (Nat.choose (k - 1) j : ℝ)) = 0 := by
      have hint := @Int.alternating_sum_range_choose (k - 1)
      have hne : k - 1 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at hint
      have hcast : ((∑ j ∈ Finset.range ((k - 1) + 1),
          ((-1 : ℤ) ^ j * ↑((k - 1).choose j)) : ℤ) : ℝ) = (0 : ℝ) := by
        exact_mod_cast hint
      simpa using hcast
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hbin
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_neg_one]
    linarith
  rw [hcongr, hreindex, halt, mul_comm]

/-- **Alternating binomial expansion of co-information for maximally entropic subtuple-independent
variables** (Section 3, lines 141 and 192–193): when `2 ≤ Fintype.card ι`, `hp : IsProbDist p`,
`hind : IsSubtupleIndependent p`, and every singleton entropy equals `1`,
$$I_k = \sum_{i = 1}^{k - 1} (-1)^{i - 1} \binom{k}{i} i + (-1)^{k - 1} H_k.$$ -/
theorem IsProbDist.mutualInfoBits_eq_alternating_binomial_of_isSubtupleIndependent
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (hk : 2 ≤ Fintype.card ι) {p : (ι → α) → ℝ} (hp : IsProbDist p)
    (hind : IsSubtupleIndependent p) (hunb : ∀ i : ι, subsetEntropyBits p {i} = 1) :
    mutualInfoBits p =
      (∑ i ∈ Finset.Icc 1 (Fintype.card ι - 1),
        (-1 : ℝ) ^ (i - 1) * ((Nat.choose (Fintype.card ι) i : ℝ) * (i : ℝ))) +
        (-1 : ℝ) ^ (Fintype.card ι - 1) * subsetEntropyBits p Finset.univ := by
  rw [sum_Icc_neg_one_pow_mul_choose_mul hk,
    IsProbDist.mutualInfoBits_eq_of_isSubtupleIndependent hp hind hk]
  simp only [hunb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpow : (-1 : ℝ) ^ Fintype.card ι = -((-1 : ℝ) ^ (Fintype.card ι - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι), pow_succ, mul_neg_one]
  rw [hpow]
  ring

end ChainRuleAndBinomialReduction

end Papers.arxiv_2103_02002
