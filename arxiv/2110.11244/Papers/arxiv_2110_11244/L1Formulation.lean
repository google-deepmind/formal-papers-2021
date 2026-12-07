module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11244.ZeroSlackEquivalence

/-!
# Three-Phase Infeasibility Analysis: Nonsmooth vs. Split-Source $L_1$ Equivalence

Exact primal equivalence between the nonsmooth $L_1$-norm Three-Phase Infeasibility Analysis (TPIA)
programs (`l1NormNLP`, `l1NormPQNLP`) and their smooth split-source reformulations (`splitL1NLP`,
`splitL1PQNLP`) obtained via `i_f = i_f^+ - i_f^-`, `i_f^+, i_f^- ≥ 0`:

1. **Objective excess identity**: `splitL1Obj ifRPos ifRNeg ifIPos ifINeg =
   l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) + 2 * ∑ i, (min ... + min ...)`.
2. **Local feasibility congruence**: on the open nonvanishing-voltage locus, local minimality on
   the domain-level feasible predicates (`IsL2TPIAFeasible`, `IsL2PQTPIAFeasible`,
   `IsSplitL1Feasible`, `IsSplitL1PQFeasible`) coincides with local minimality on the
   `NonlinearProgram.feasibleSet`s.
3. **Minimizer equivalences & automatic complementarity**: forward global and local minimizer lifts
   via `(max · 0, max (-·) 0)`, automatic branch complementarity `ifRPos * ifRNeg = 0` and
   `ifIPos * ifINeg = 0` at every local minimizer of the split-source programs, full two-way
   equivalences between `splitL1` and `l1Norm` minimizers (both variable-`Q` and PQ-bus), and
   exact optimal-value (`sInf`) equality.

## Main declarations

- `Papers.arxiv_2110_11244.splitL1Obj_eq_l1NormObj_add_two_sum_min`
- `Papers.arxiv_2110_11244.isLocalMinOn_isL2TPIAFeasible_iff_l1NormNLP`
- `Papers.arxiv_2110_11244.isLocalMinOn_isL2PQTPIAFeasible_iff_l1NormPQNLP`
- `Papers.arxiv_2110_11244.isLocalMinOn_isSplitL1Feasible_iff_splitL1NLP`
- `Papers.arxiv_2110_11244.isLocalMinOn_isSplitL1PQFeasible_iff_splitL1PQNLP`
- `Papers.arxiv_2110_11244.isLocalMinOn_splitL1_posPart_negPart_of_l1Norm`
- `Papers.arxiv_2110_11244.isLocalMinOn_splitL1PQ_posPart_negPart_of_l1Norm`
- `Papers.arxiv_2110_11244.isMinOn_splitL1_posPart_negPart_of_l1Norm`
- `Papers.arxiv_2110_11244.isMinOn_splitL1PQ_posPart_negPart_of_l1Norm`
- `Papers.arxiv_2110_11244.splitL1_branch_complementarity_of_isLocalMinOn`
- `Papers.arxiv_2110_11244.splitL1PQ_branch_complementarity_of_isLocalMinOn`
- `Papers.arxiv_2110_11244.isLocalMinOn_splitL1_iff_l1Norm`
- `Papers.arxiv_2110_11244.isLocalMinOn_splitL1PQ_iff_l1NormPQ`
- `Papers.arxiv_2110_11244.isMinOn_splitL1_iff_l1Norm`
- `Papers.arxiv_2110_11244.isMinOn_splitL1PQ_iff_l1NormPQ`
- `Papers.arxiv_2110_11244.sInf_l1Norm_eq_sInf_splitL1`
- `Papers.arxiv_2110_11244.sInf_l1NormPQ_eq_sInf_splitL1PQ`

## Source correspondence

Anchored to `arXiv:2110.11244v2`:

- `Methodology.tex` (lines 77–115): equivalence between the nonsmooth $L_1$ formulation and the
  smooth positive/negative split current-source reformulation.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology BigOperators

open Optimization

namespace Papers.arxiv_2110_11244

/-! ### Nonsmooth vs. Smooth Split-Source L1 TPIA Equivalence -/

section L1Equivalence

private lemma max_pos_sub_max_neg_l1 (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), zero_sub, neg_neg]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]

private lemma add_eq_abs_sub_add_two_min (a b : ℝ) : a + b = |a - b| + 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma min_eq_zero_of_nonneg {a b : ℝ} (hmin : min a b = 0) :
    (a = 0 ∨ b = 0) ∧ a * b = 0 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at hmin
    exact ⟨Or.inl hmin, by rw [hmin, zero_mul]⟩
  · rw [min_eq_right h] at hmin
    exact ⟨Or.inr hmin, by rw [hmin, mul_zero]⟩

private lemma max_sub_eq_of_mul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hmul : a * b = 0) :
    max (a - b) 0 = a ∧ max (-(a - b)) 0 = b := by
  rcases mul_eq_zero.1 hmul with rfl | rfl
  · rw [zero_sub, max_eq_right (neg_nonpos.2 hb), neg_neg, max_eq_left hb]
    exact ⟨rfl, rfl⟩
  · rw [sub_zero, max_eq_left ha, max_eq_right (neg_nonpos.2 ha)]
    exact ⟨rfl, rfl⟩

private lemma isOpen_isNonvanishingVoltage (ι : Type*) [Finite ι] :
    IsOpen {v : (ι → ℝ) × (ι → ℝ) | IsNonvanishingVoltage v.1 v.2} := by
  have heq : {v : (ι → ℝ) × (ι → ℝ) | IsNonvanishingVoltage v.1 v.2} =
      ⋂ i : ι, {v : (ι → ℝ) × (ι → ℝ) | 0 < (v.1 i) ^ 2 + (v.2 i) ^ 2} := by
    ext v
    simp only [mem_iInter, isNonvanishingVoltage_iff, voltageMagSq_apply]
    exact Iff.rfl
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun v : (ι → ℝ) × (ι → ℝ) ↦ (v.1 i) ^ 2 + (v.2 i) ^ 2) :=
    (((continuous_apply i).comp continuous_fst).pow 2).add
      (((continuous_apply i).comp continuous_snd).pow 2)
  exact isOpen_Ioi.preimage hcont

private lemma isLocalMinOn_congr_of_open_nhds {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {S₁ S₂ U : Set E} {x : E} (hU : IsOpen U) (hxU : x ∈ U)
    (hagree : ∀ y ∈ U, y ∈ S₁ ↔ y ∈ S₂) :
    IsLocalMinOn f S₁ x ↔ IsLocalMinOn f S₂ x := by
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hxU
  rw [IsLocalMinOn, IsMinFilter, IsLocalMinOn, IsMinFilter,
    eventually_nhdsWithin_iff, eventually_nhdsWithin_iff]
  constructor
  · intro h
    filter_upwards [hnhds, h] with y hyU hy hS₂
    exact hy ((hagree y hyU).2 hS₂)
  · intro h
    filter_upwards [hnhds, h] with y hyU hy hS₁
    exact hy ((hagree y hyU).1 hS₁)

private noncomputable def splitToUnsplit {ι : Type*} : SplitL1Primal ι → TPIAPrimal ι :=
  fun y ↦ (y.1 - y.2.1, y.2.2.1 - y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2)

private lemma continuous_splitToUnsplit {ι : Type*} : Continuous (splitToUnsplit (ι := ι)) := by
  unfold splitToUnsplit; fun_prop

private noncomputable def unsplitToSplit {ι : Type*} : TPIAPrimal ι → SplitL1Primal ι :=
  fun x ↦ (fun i ↦ max (x.1 i) 0, fun i ↦ max (-x.1 i) 0,
    fun i ↦ max (x.2.1 i) 0, fun i ↦ max (-x.2.1 i) 0, x.2.2.1, x.2.2.2.1, x.2.2.2.2)

private lemma continuous_unsplitToSplit {ι : Type*} : Continuous (unsplitToSplit (ι := ι)) := by
  have hmax (f : TPIAPrimal ι → ι → ℝ) (hf : Continuous f) :
      Continuous (fun x i ↦ max (f x i) (0 : ℝ)) :=
    continuous_pi fun i ↦ ((continuous_apply i).comp hf).max continuous_const
  exact (hmax _ continuous_fst).prodMk ((hmax _ continuous_fst.neg).prodMk
    ((hmax _ (continuous_fst.comp continuous_snd)).prodMk
      ((hmax _ (continuous_fst.comp continuous_snd).neg).prodMk
        (continuous_snd.comp continuous_snd))))

private noncomputable def splitPQToUnsplit {ι : Type*} : SplitL1PQPrimal ι → TPIAPQPrimal ι :=
  fun y ↦ (y.1 - y.2.1, y.2.2.1 - y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2)

private lemma continuous_splitPQToUnsplit {ι : Type*} :
    Continuous (splitPQToUnsplit (ι := ι)) := by
  unfold splitPQToUnsplit; fun_prop

private noncomputable def unsplitPQToSplit {ι : Type*} : TPIAPQPrimal ι → SplitL1PQPrimal ι :=
  fun x ↦ (fun i ↦ max (x.1 i) 0, fun i ↦ max (-x.1 i) 0,
    fun i ↦ max (x.2.1 i) 0, fun i ↦ max (-x.2.1 i) 0, x.2.2.1, x.2.2.2)

private lemma continuous_unsplitPQToSplit {ι : Type*} :
    Continuous (unsplitPQToSplit (ι := ι)) := by
  have hmax (f : TPIAPQPrimal ι → ι → ℝ) (hf : Continuous f) :
      Continuous (fun x i ↦ max (f x i) (0 : ℝ)) :=
    continuous_pi fun i ↦ ((continuous_apply i).comp hf).max continuous_const
  exact (hmax _ continuous_fst).prodMk ((hmax _ continuous_fst.neg).prodMk
    ((hmax _ (continuous_fst.comp continuous_snd)).prodMk
      ((hmax _ (continuous_fst.comp continuous_snd).neg).prodMk
        (continuous_snd.comp continuous_snd))))

private lemma unsplitToSplit_eq_of_mul_eq_zero {ι : Type*}
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hRP : ∀ i, 0 ≤ ifRPos i) (hRN : ∀ i, 0 ≤ ifRNeg i)
    (hIP : ∀ i, 0 ≤ ifIPos i) (hIN : ∀ i, 0 ≤ ifINeg i)
    (hRmul : ∀ i, ifRPos i * ifRNeg i = 0) (hImul : ∀ i, ifIPos i * ifINeg i = 0) :
    unsplitToSplit (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI, q) =
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) := by
  refine Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hRP i) (hRN i) (hRmul i)).1)
    (Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hRP i) (hRN i) (hRmul i)).2)
      (Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hIP i) (hIN i) (hImul i)).1)
        (Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hIP i) (hIN i) (hImul i)).2) rfl)))

private lemma unsplitPQToSplit_eq_of_mul_eq_zero {ι : Type*}
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hRP : ∀ i, 0 ≤ ifRPos i) (hRN : ∀ i, 0 ≤ ifRNeg i)
    (hIP : ∀ i, 0 ≤ ifIPos i) (hIN : ∀ i, 0 ≤ ifINeg i)
    (hRmul : ∀ i, ifRPos i * ifRNeg i = 0) (hImul : ∀ i, ifIPos i * ifINeg i = 0) :
    unsplitPQToSplit (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI) =
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
  refine Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hRP i) (hRN i) (hRmul i)).1)
    (Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hRP i) (hRN i) (hRmul i)).2)
      (Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hIP i) (hIN i) (hImul i)).1)
        (Prod.ext (funext fun i ↦ (max_sub_eq_of_mul_eq_zero (hIP i) (hIN i) (hImul i)).2) rfl)))

/-- Exact split-source objective excess identity:
`splitL1Obj ifRPos ifRNeg ifIPos ifINeg = l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) +
2 * ∑ i, (min (ifRPos i) (ifRNeg i) + min (ifIPos i) (ifINeg i))`. -/
theorem splitL1Obj_eq_l1NormObj_add_two_sum_min {ι : Type*} [Fintype ι]
    (ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) :
    splitL1Obj ifRPos ifRNeg ifIPos ifINeg =
      l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) +
        2 * ∑ i, (min (ifRPos i) (ifRNeg i) + min (ifIPos i) (ifINeg i)) := by
  rw [splitL1Obj_def, l1NormObj_def, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  linarith [add_eq_abs_sub_add_two_min (ifRPos i) (ifRNeg i),
    add_eq_abs_sub_add_two_min (ifIPos i) (ifINeg i)]

private lemma isLocalMinOn_nonvanishing_iff {ι E : Type*} [Finite ι] [TopologicalSpace E]
    (obj : E → ℝ) (S₁ S₂ : Set E) (projV : E → (ι → ℝ) × (ι → ℝ)) (hproj : Continuous projV)
    {x : E} (hx : IsNonvanishingVoltage (projV x).1 (projV x).2)
    (hagree : ∀ y, IsNonvanishingVoltage (projV y).1 (projV y).2 → (y ∈ S₁ ↔ y ∈ S₂)) :
    IsLocalMinOn obj S₁ x ↔ IsLocalMinOn obj S₂ x :=
  isLocalMinOn_congr_of_open_nhds ((isOpen_isNonvanishingVoltage ι).preimage hproj) hx hagree

/-- At any nonvanishing-voltage point, local minimality of `(l1NormNLP net).obj` on the
nonvanishing-voltage feasible set coincides with local minimality on `(l1NormNLP net).feasibleSet`.
-/
theorem isLocalMinOn_isL2TPIAFeasible_iff_l1NormNLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsLocalMinOn (l1NormNLP net).obj
        {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} (ifR, ifI, vR, vI, q) ↔
      IsLocalMinOn (l1NormNLP net).obj (l1NormNLP net).feasibleSet (ifR, ifI, vR, vI, q) :=
  isLocalMinOn_nonvanishing_iff _ _ _ (fun x : TPIAPrimal ι ↦ (x.2.2.1, x.2.2.2.1))
    (by fun_prop) hV fun _ hx ↦ isL2TPIAFeasible_iff_l1NormNLP_isFeasible net hx

/-- PQ-bus counterpart of `isLocalMinOn_isL2TPIAFeasible_iff_l1NormNLP`. -/
theorem isLocalMinOn_isL2PQTPIAFeasible_iff_l1NormPQNLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsLocalMinOn (l1NormPQNLP net).obj
        {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2} (ifR, ifI, vR, vI) ↔
      IsLocalMinOn (l1NormPQNLP net).obj (l1NormPQNLP net).feasibleSet (ifR, ifI, vR, vI) :=
  isLocalMinOn_nonvanishing_iff _ _ _ (fun x : TPIAPQPrimal ι ↦ (x.2.2.1, x.2.2.2))
    (by fun_prop) hV fun _ hx ↦ isL2PQTPIAFeasible_iff_l1NormPQNLP_isFeasible net hx

/-- At any nonvanishing-voltage point, local minimality of `(splitL1NLP net).obj` on the
nonvanishing-voltage split feasible set coincides with local minimality on
`(splitL1NLP net).feasibleSet`. -/
theorem isLocalMinOn_isSplitL1Feasible_iff_splitL1NLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    IsLocalMinOn (splitL1NLP net).obj
        {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
          y.2.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) ↔
      IsLocalMinOn (splitL1NLP net).obj (splitL1NLP net).feasibleSet
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) :=
  isLocalMinOn_nonvanishing_iff _ _ _ (fun y : SplitL1Primal ι ↦ (y.2.2.2.2.1, y.2.2.2.2.2.1))
    (by fun_prop) hV fun _ hy ↦ isSplitL1Feasible_iff_splitL1NLP_isFeasible net hy

/-- PQ-bus counterpart of `isLocalMinOn_isSplitL1Feasible_iff_splitL1NLP`. -/
theorem isLocalMinOn_isSplitL1PQFeasible_iff_splitL1PQNLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    IsLocalMinOn (splitL1PQNLP net).obj
        {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) ↔
      IsLocalMinOn (splitL1PQNLP net).obj (splitL1PQNLP net).feasibleSet
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) :=
  isLocalMinOn_nonvanishing_iff _ _ _ (fun y : SplitL1PQPrimal ι ↦ (y.2.2.2.2.1, y.2.2.2.2.2))
    (by fun_prop) hV fun _ hy ↦ isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible net hy

private lemma isLocalMinOn_of_pullback {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ) (S₁ : Set E₁) (S₂ : Set E₂)
    (σ : E₁ → E₂) (x₀ : E₁) (y₀ : E₂)
    (hσ_cont : Continuous σ) (hinv : σ x₀ = y₀) (heq : f₁ x₀ = f₂ y₀)
    (hS : ∀ x ∈ S₁, σ x ∈ S₂) (hle : ∀ x ∈ S₁, f₂ (σ x) ≤ f₁ x)
    (hmin : IsLocalMinOn f₂ S₂ y₀) :
    IsLocalMinOn f₁ S₁ x₀ := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have htend : Tendsto σ (𝓝 x₀) (𝓝 y₀) := by
    have ht : Tendsto σ (𝓝 x₀) (𝓝 (σ x₀)) := hσ_cont.continuousAt
    rwa [hinv] at ht
  filter_upwards [htend.eventually hmin] with x hx hxS
  exact heq.trans_le ((hx (hS x hxS)).trans (hle x hxS))

private lemma isMinOn_of_pullback {E₁ E₂ : Type*}
    (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ) (S₁ : Set E₁) (S₂ : Set E₂)
    (σ : E₁ → E₂) (x₀ : E₁) (y₀ : E₂)
    (heq : f₁ x₀ = f₂ y₀) (hS : ∀ x ∈ S₁, σ x ∈ S₂) (hle : ∀ x ∈ S₁, f₂ (σ x) ≤ f₁ x)
    (hmin : IsMinOn f₂ S₂ y₀) :
    IsMinOn f₁ S₁ x₀ := fun x hx ↦
  heq.trans_le ((hmin (hS x hx)).trans (hle x hx))

/-- Forward local-minimizer equivalence from `l1NormNLP` to `splitL1NLP` via positive/negative
part splitting on the nonvanishing-voltage feasible sets. -/
theorem isLocalMinOn_splitL1_posPart_negPart_of_l1Norm {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI q : ι → ℝ}
    (hmin : IsLocalMinOn (l1NormNLP net).obj
      {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} (ifR, ifI, vR, vI, q)) :
    IsLocalMinOn (splitL1NLP net).obj
      {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
        y.2.2.2.2.2.2}
      (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
        fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI, q) :=
  isLocalMinOn_of_pullback (splitL1NLP net).obj (l1NormNLP net).obj _ _ splitToUnsplit
    (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
      fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI, q)
    (ifR, ifI, vR, vI, q)
    (continuous_splitToUnsplit (ι := ι))
    (Prod.ext (funext fun i ↦ max_pos_sub_max_neg_l1 (ifR i))
      (Prod.ext (funext fun i ↦ max_pos_sub_max_neg_l1 (ifI i)) rfl))
    (by rw [splitL1NLP_obj, l1NormNLP_obj, splitL1Obj_pos_neg_eq_l1NormObj])
    (fun _ hy ↦ isL2TPIAFeasible_of_isSplitL1Feasible hy)
    (fun y hy ↦ by
      have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hy |>.2.2.2
      rw [l1NormNLP_obj, splitL1NLP_obj]
      exact l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2) hmin

/-- Forward PQ-bus local-minimizer equivalence from `l1NormPQNLP` to `splitL1PQNLP`. -/
theorem isLocalMinOn_splitL1PQ_posPart_negPart_of_l1Norm {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hmin : IsLocalMinOn (l1NormPQNLP net).obj
      {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2} (ifR, ifI, vR, vI)) :
    IsLocalMinOn (splitL1PQNLP net).obj
      {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
      (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
        fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI) :=
  isLocalMinOn_of_pullback (splitL1PQNLP net).obj (l1NormPQNLP net).obj _ _ splitPQToUnsplit
    (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
      fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI)
    (ifR, ifI, vR, vI)
    (continuous_splitPQToUnsplit (ι := ι))
    (Prod.ext (funext fun i ↦ max_pos_sub_max_neg_l1 (ifR i))
      (Prod.ext (funext fun i ↦ max_pos_sub_max_neg_l1 (ifI i)) rfl))
    (by rw [splitL1PQNLP_obj, l1NormPQNLP_obj, splitL1Obj_pos_neg_eq_l1NormObj])
    (fun _ hy ↦ (isL2PQTPIAFeasible_iff _ _ _ _ _).2
      (isL2TPIAFeasible_of_isSplitL1Feasible ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy)))
    (fun y hy ↦ by
      have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
        ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy)).2.2.2
      rw [l1NormPQNLP_obj, splitL1PQNLP_obj]
      exact l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2) hmin

/-- Forward global-minimizer equivalence from `l1NormNLP` to `splitL1NLP` on the
nonvanishing-voltage feasible sets. -/
theorem isMinOn_splitL1_posPart_negPart_of_l1Norm {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI q : ι → ℝ}
    (hmin : IsMinOn (l1NormNLP net).obj
      {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} (ifR, ifI, vR, vI, q)) :
    IsMinOn (splitL1NLP net).obj
      {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
        y.2.2.2.2.2.2}
      (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
        fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI, q) :=
  isMinOn_of_pullback (splitL1NLP net).obj (l1NormNLP net).obj _ _ splitToUnsplit
    (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
      fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI, q)
    (ifR, ifI, vR, vI, q)
    (by rw [splitL1NLP_obj, l1NormNLP_obj, splitL1Obj_pos_neg_eq_l1NormObj])
    (fun _ hy ↦ isL2TPIAFeasible_of_isSplitL1Feasible hy)
    (fun y hy ↦ by
      have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hy |>.2.2.2
      rw [l1NormNLP_obj, splitL1NLP_obj]
      exact l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2) hmin

/-- Forward PQ-bus global-minimizer equivalence from `l1NormPQNLP` to `splitL1PQNLP`. -/
theorem isMinOn_splitL1PQ_posPart_negPart_of_l1Norm {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hmin : IsMinOn (l1NormPQNLP net).obj
      {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2} (ifR, ifI, vR, vI)) :
    IsMinOn (splitL1PQNLP net).obj
      {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
      (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
        fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI) :=
  isMinOn_of_pullback (splitL1PQNLP net).obj (l1NormPQNLP net).obj _ _ splitPQToUnsplit
    (fun i ↦ max (ifR i) 0, fun i ↦ max (-ifR i) 0,
      fun i ↦ max (ifI i) 0, fun i ↦ max (-ifI i) 0, vR, vI)
    (ifR, ifI, vR, vI)
    (by rw [splitL1PQNLP_obj, l1NormPQNLP_obj, splitL1Obj_pos_neg_eq_l1NormObj])
    (fun _ hy ↦ (isL2PQTPIAFeasible_iff _ _ _ _ _).2
      (isL2TPIAFeasible_of_isSplitL1Feasible ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy)))
    (fun y hy ↦ by
      have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
        ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy)).2.2.2
      rw [l1NormPQNLP_obj, splitL1PQNLP_obj]
      exact l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2) hmin

private lemma branch_complementarity_of_curve {ι E : Type*} [Fintype ι]
    [TopologicalSpace E] (obj : E → ℝ) (S : Set E) (y₀ : E)
    (ifRPos ifRNeg ifIPos ifINeg : ι → ℝ)
    (hRP : ∀ i, 0 ≤ ifRPos i) (hRN : ∀ i, 0 ≤ ifRNeg i)
    (hIP : ∀ i, 0 ≤ ifIPos i) (hIN : ∀ i, 0 ≤ ifINeg i)
    (hmin : IsLocalMinOn obj S y₀)
    (γ : ℝ → E) (hγ0 : γ 0 = y₀) (hγ_cont : Continuous γ)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S)
    (hobj0 : obj y₀ = splitL1Obj ifRPos ifRNeg ifIPos ifINeg)
    (hobjt : ∀ t : ℝ, obj (γ t) = splitL1Obj ifRPos ifRNeg ifIPos ifINeg -
      2 * t * ∑ i, (min (ifRPos i) (ifRNeg i) + min (ifIPos i) (ifINeg i))) :
    (∀ i, (ifRPos i = 0 ∨ ifRNeg i = 0) ∧ (ifIPos i = 0 ∨ ifINeg i = 0) ∧
      ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg = l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S → obj y₀ ≤ obj (γ t) := by
    have ht : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (γ 0)) := hγ_cont.continuousAt
    rw [hγ0] at ht; exact ht.eventually hmin
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h0
  let t : ℝ := min (r / 2) (1 / 2)
  have htpos : 0 < t := lt_min (half_pos hr) (by norm_num)
  have hle : obj y₀ ≤ obj (γ t) := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
    (hγ_mem t ⟨htpos.le, (min_le_right _ _).trans (by norm_num)⟩)
  rw [hobj0, hobjt t] at hle
  have hsum_le : ∑ i : ι, (min (ifRPos i) (ifRNeg i) + min (ifIPos i) (ifINeg i)) ≤ 0 := by
    nlinarith
  have hnn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ min (ifRPos i) (ifRNeg i) + min (ifIPos i) (ifINeg i) := fun i _ ↦
    add_nonneg (le_min (hRP i) (hRN i)) (le_min (hIP i) (hIN i))
  have hsum_zero :
      ∑ i : ι, (min (ifRPos i) (ifRNeg i) + min (ifIPos i) (ifINeg i)) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hnn)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum_zero
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi := hsum_zero i (Finset.mem_univ i)
    obtain ⟨hRor, hRmul⟩ := min_eq_zero_of_nonneg (show min (ifRPos i) (ifRNeg i) = 0 by
      linarith [le_min (hRP i) (hRN i), le_min (hIP i) (hIN i)])
    obtain ⟨hIor, hImul⟩ := min_eq_zero_of_nonneg (show min (ifIPos i) (ifINeg i) = 0 by
      linarith [le_min (hRP i) (hRN i), le_min (hIP i) (hIN i)])
    exact ⟨hRor, hIor, hRmul, hImul⟩
  · rw [splitL1Obj_eq_l1NormObj_add_two_sum_min, Finset.sum_eq_zero (fun i hi ↦ hsum_zero i hi),
      mul_zero, add_zero]

private lemma splitL1Obj_sub_cancel_curve {ι : Type*} [Fintype ι]
    (ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) (t : ℝ) :
    let δR : ι → ℝ := fun i ↦ min (ifRPos i) (ifRNeg i)
    let δI : ι → ℝ := fun i ↦ min (ifIPos i) (ifINeg i)
    splitL1Obj (ifRPos - t • δR) (ifRNeg - t • δR) (ifIPos - t • δI) (ifINeg - t • δI) =
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg - 2 * t * ∑ i, (δR i + δI i) := by
  intro δR δI
  rw [splitL1Obj_def, splitL1Obj_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma splitL1_curve_pair_prop {ι : Type*} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {t : ℝ} (ht : t ≤ 1) :
    let δ : ι → ℝ := fun i ↦ min (a i) (b i)
    (a - t • δ) - (b - t • δ) = a - b ∧
      (∀ i, 0 ≤ (a - t • δ) i) ∧ (∀ i, 0 ≤ (b - t • δ) i) := by
  intro δ
  refine ⟨by ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · linarith [(mul_le_of_le_one_left (le_min (ha i) (hb i)) ht).trans (min_le_left _ _),
      show (a - t • δ) i = a i - t * δ i from rfl]
  · linarith [(mul_le_of_le_one_left (le_min (ha i) (hb i)) ht).trans (min_le_right _ _),
      show (b - t • δ) i = b i - t * δ i from rfl]

/-- Automatic branch complementarity at any local minimizer of `splitL1NLP` on the
nonvanishing-voltage split feasible set. -/
theorem splitL1_branch_complementarity_of_isLocalMinOn {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hfeas : IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q)
    (hmin : IsLocalMinOn (splitL1NLP net).obj
      {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
        y.2.2.2.2.2.2}
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)) :
    (∀ i, (ifRPos i = 0 ∨ ifRNeg i = 0) ∧ (ifIPos i = 0 ∨ ifINeg i = 0) ∧
      ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg = l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) := by
  obtain ⟨hV, hR, hI, hRP, hRN, hIP, hIN⟩ := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas
  let δR : ι → ℝ := fun i ↦ min (ifRPos i) (ifRNeg i)
  let δI : ι → ℝ := fun i ↦ min (ifIPos i) (ifINeg i)
  let γ : ℝ → SplitL1Primal ι := fun t ↦
    (ifRPos - t • δR, ifRNeg - t • δR, ifIPos - t • δI, ifINeg - t • δI, vR, vI, q)
  refine branch_complementarity_of_curve (splitL1NLP net).obj _ _ ifRPos ifRNeg ifIPos ifINeg
    hRP hRN hIP hIN hmin γ (by simp [γ]) (by unfold γ; fun_prop) (fun t ht ↦ ?_)
    (by rw [splitL1NLP_obj]) (fun t ↦ ?_)
  · dsimp only [γ]; rw [mem_ofPred_eq, isSplitL1Feasible_iff]
    obtain ⟨hsubR, hRP', hRN'⟩ := splitL1_curve_pair_prop hRP hRN ht.2
    obtain ⟨hsubI, hIP', hIN'⟩ := splitL1_curve_pair_prop hIP hIN ht.2
    exact ⟨hV, by rwa [hsubR], by rwa [hsubI], hRP', hRN', hIP', hIN'⟩
  · rw [splitL1NLP_obj]; exact splitL1Obj_sub_cancel_curve ifRPos ifRNeg ifIPos ifINeg t

/-- PQ-bus counterpart of `splitL1_branch_complementarity_of_isLocalMinOn`. -/
theorem splitL1PQ_branch_complementarity_of_isLocalMinOn {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hfeas : IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI)
    (hmin : IsLocalMinOn (splitL1PQNLP net).obj
      {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) :
    (∀ i, (ifRPos i = 0 ∨ ifRNeg i = 0) ∧ (ifIPos i = 0 ∨ ifINeg i = 0) ∧
      ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg = l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) := by
  obtain ⟨hV, hR, hI, hRP, hRN, hIP, hIN⟩ :=
    (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas)
  let δR : ι → ℝ := fun i ↦ min (ifRPos i) (ifRNeg i)
  let δI : ι → ℝ := fun i ↦ min (ifIPos i) (ifINeg i)
  let γ : ℝ → SplitL1PQPrimal ι := fun t ↦
    (ifRPos - t • δR, ifRNeg - t • δR, ifIPos - t • δI, ifINeg - t • δI, vR, vI)
  refine branch_complementarity_of_curve (splitL1PQNLP net).obj _ _ ifRPos ifRNeg ifIPos ifINeg
    hRP hRN hIP hIN hmin γ (by simp [γ]) (by unfold γ; fun_prop) (fun t ht ↦ ?_)
    (by rw [splitL1PQNLP_obj]) (fun t ↦ ?_)
  · dsimp only [γ]; rw [mem_ofPred_eq, isSplitL1PQFeasible_iff, isSplitL1Feasible_iff]
    obtain ⟨hsubR, hRP', hRN'⟩ := splitL1_curve_pair_prop hRP hRN ht.2
    obtain ⟨hsubI, hIP', hIN'⟩ := splitL1_curve_pair_prop hIP hIN ht.2
    exact ⟨hV, by rwa [hsubR], by rwa [hsubI], hRP', hRN', hIP', hIN'⟩
  · rw [splitL1PQNLP_obj]; exact splitL1Obj_sub_cancel_curve ifRPos ifRNeg ifIPos ifINeg t

/-- Exact characterization of local minimizers of `splitL1NLP` on the nonvanishing-voltage split
feasible set. -/
theorem isLocalMinOn_splitL1_iff_l1Norm {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} :
    (IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
      IsLocalMinOn (splitL1NLP net).obj
        {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
          y.2.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)) ↔
      (IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
        (∀ i, ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
        IsLocalMinOn (l1NormNLP net).obj
          {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}
          (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI, q)) := by
  let y₀ : SplitL1Primal ι := (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hcomp, heq⟩ := splitL1_branch_complementarity_of_isLocalMinOn net hfeas hmin
    have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hinv : unsplitToSplit (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI, q) = y₀ :=
      unsplitToSplit_eq_of_mul_eq_zero hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
        (fun i ↦ (hcomp i).2.2.1) (fun i ↦ (hcomp i).2.2.2)
    refine ⟨hfeas, fun i ↦ ⟨(hcomp i).2.2.1, (hcomp i).2.2.2⟩,
      isLocalMinOn_of_pullback (l1NormNLP net).obj (splitL1NLP net).obj _ _ unsplitToSplit
        (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI, q) y₀
        (continuous_unsplitToSplit (ι := ι)) hinv
        (by rw [l1NormNLP_obj, splitL1NLP_obj, heq])
        (fun _ hx ↦ isSplitL1Feasible_of_isL2TPIAFeasible hx)
        (fun x _ ↦ by
          rw [splitL1NLP_obj, l1NormNLP_obj]
          exact (splitL1Obj_pos_neg_eq_l1NormObj x.1 x.2.1).le) hmin⟩
  · rintro ⟨hfeas, hcomp, hmin⟩
    have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hinv := unsplitToSplit_eq_of_mul_eq_zero hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
      (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2) (vR := vR) (vI := vI) (q := q)
    have hmin' := isLocalMinOn_splitL1_posPart_negPart_of_l1Norm net hmin
    rw [show (fun i ↦ max ((ifRPos - ifRNeg) i) 0, fun i ↦ max (-(ifRPos - ifRNeg) i) 0,
        fun i ↦ max ((ifIPos - ifINeg) i) 0, fun i ↦ max (-(ifIPos - ifINeg) i) 0,
        vR, vI, q) = y₀ from hinv] at hmin'
    exact ⟨hfeas, hmin'⟩

/-- Exact PQ-bus characterization of local minimizers of `splitL1PQNLP` on the
nonvanishing-voltage split feasible set. -/
theorem isLocalMinOn_splitL1PQ_iff_l1NormPQ {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} :
    (IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      IsLocalMinOn (splitL1PQNLP net).obj
        {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) ↔
      (IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
        (∀ i, ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
        IsLocalMinOn (l1NormPQNLP net).obj
          {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2}
          (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI)) := by
  let y₀ : SplitL1PQPrimal ι := (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hcomp, heq⟩ := splitL1PQ_branch_complementarity_of_isLocalMinOn net hfeas hmin
    have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
      ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas)).2.2.2
    have hinv : unsplitPQToSplit (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI) = y₀ :=
      unsplitPQToSplit_eq_of_mul_eq_zero hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
        (fun i ↦ (hcomp i).2.2.1) (fun i ↦ (hcomp i).2.2.2)
    refine ⟨hfeas, fun i ↦ ⟨(hcomp i).2.2.1, (hcomp i).2.2.2⟩,
      isLocalMinOn_of_pullback (l1NormPQNLP net).obj (splitL1PQNLP net).obj _ _ unsplitPQToSplit
        (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI) y₀
        (continuous_unsplitPQToSplit (ι := ι)) hinv
        (by rw [l1NormPQNLP_obj, splitL1PQNLP_obj, heq])
        (fun _ hx ↦ (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).2
          (isSplitL1Feasible_of_isL2TPIAFeasible ((isL2PQTPIAFeasible_iff _ _ _ _ _).1 hx)))
        (fun x _ ↦ by
          rw [splitL1PQNLP_obj, l1NormPQNLP_obj]
          exact (splitL1Obj_pos_neg_eq_l1NormObj x.1 x.2.1).le)
        hmin⟩
  · rintro ⟨hfeas, hcomp, hmin⟩
    have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
      ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas)).2.2.2
    have hinv := unsplitPQToSplit_eq_of_mul_eq_zero hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
      (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2) (vR := vR) (vI := vI)
    have hmin' := isLocalMinOn_splitL1PQ_posPart_negPart_of_l1Norm net hmin
    rw [show (fun i ↦ max ((ifRPos - ifRNeg) i) 0, fun i ↦ max (-(ifRPos - ifRNeg) i) 0,
        fun i ↦ max ((ifIPos - ifINeg) i) 0, fun i ↦ max (-(ifIPos - ifINeg) i) 0,
        vR, vI) = y₀ from hinv] at hmin'
    exact ⟨hfeas, hmin'⟩

/-- Exact global-minimizer equivalence between `splitL1NLP` and `l1NormNLP` on the
nonvanishing-voltage feasible sets. -/
theorem isMinOn_splitL1_iff_l1Norm {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} :
    (IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
      IsMinOn (splitL1NLP net).obj
        {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
          y.2.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)) ↔
      (IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
        (∀ i, ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
        IsMinOn (l1NormNLP net).obj
          {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}
          (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI, q)) := by
  let y₀ : SplitL1Primal ι := (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hcomp, heq⟩ :=
      splitL1_branch_complementarity_of_isLocalMinOn net hfeas hmin.isLocalMinOn
    exact ⟨hfeas, fun i ↦ ⟨(hcomp i).2.2.1, (hcomp i).2.2.2⟩,
      isMinOn_of_pullback (l1NormNLP net).obj (splitL1NLP net).obj _ _ unsplitToSplit
        (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI, q) y₀
        (by rw [l1NormNLP_obj, splitL1NLP_obj, heq])
        (fun _ hx ↦ isSplitL1Feasible_of_isL2TPIAFeasible hx)
        (fun x _ ↦ by
          rw [splitL1NLP_obj, l1NormNLP_obj]
          exact (splitL1Obj_pos_neg_eq_l1NormObj x.1 x.2.1).le) hmin⟩
  · rintro ⟨hfeas, hcomp, hmin⟩
    have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hinv := unsplitToSplit_eq_of_mul_eq_zero hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
      (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2) (vR := vR) (vI := vI) (q := q)
    have hmin' := isMinOn_splitL1_posPart_negPart_of_l1Norm net hmin
    rw [show (fun i ↦ max ((ifRPos - ifRNeg) i) 0, fun i ↦ max (-(ifRPos - ifRNeg) i) 0,
        fun i ↦ max ((ifIPos - ifINeg) i) 0, fun i ↦ max (-(ifIPos - ifINeg) i) 0,
        vR, vI, q) = y₀ from hinv] at hmin'
    exact ⟨hfeas, hmin'⟩

/-- Exact PQ-bus global-minimizer equivalence between `splitL1PQNLP` and `l1NormPQNLP` on the
nonvanishing-voltage feasible sets. -/
theorem isMinOn_splitL1PQ_iff_l1NormPQ {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} :
    (IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      IsMinOn (splitL1PQNLP net).obj
        {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) ↔
      (IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
        (∀ i, ifRPos i * ifRNeg i = 0 ∧ ifIPos i * ifINeg i = 0) ∧
        IsMinOn (l1NormPQNLP net).obj
          {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2}
          (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI)) := by
  let y₀ : SplitL1PQPrimal ι := (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hcomp, heq⟩ :=
      splitL1PQ_branch_complementarity_of_isLocalMinOn net hfeas hmin.isLocalMinOn
    exact ⟨hfeas, fun i ↦ ⟨(hcomp i).2.2.1, (hcomp i).2.2.2⟩,
      isMinOn_of_pullback (l1NormPQNLP net).obj (splitL1PQNLP net).obj _ _ unsplitPQToSplit
        (ifRPos - ifRNeg, ifIPos - ifINeg, vR, vI) y₀
        (by rw [l1NormPQNLP_obj, splitL1PQNLP_obj, heq])
        (fun _ hx ↦ (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).2
          (isSplitL1Feasible_of_isL2TPIAFeasible ((isL2PQTPIAFeasible_iff _ _ _ _ _).1 hx)))
        (fun x _ ↦ by
          rw [splitL1PQNLP_obj, l1NormPQNLP_obj]
          exact (splitL1Obj_pos_neg_eq_l1NormObj x.1 x.2.1).le) hmin⟩
  · rintro ⟨hfeas, hcomp, hmin⟩
    have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
      ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas)).2.2.2
    have hinv := unsplitPQToSplit_eq_of_mul_eq_zero hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
      (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2) (vR := vR) (vI := vI)
    have hmin' := isMinOn_splitL1PQ_posPart_negPart_of_l1Norm net hmin
    rw [show (fun i ↦ max ((ifRPos - ifRNeg) i) 0, fun i ↦ max (-(ifRPos - ifRNeg) i) 0,
        fun i ↦ max ((ifIPos - ifINeg) i) 0, fun i ↦ max (-(ifIPos - ifINeg) i) 0,
        vR, vI) = y₀ from hinv] at hmin'
    exact ⟨hfeas, hmin'⟩

private lemma sInf_eq_of_retract {E₁ E₂ : Type*} (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ)
    (S₁ : Set E₁) (S₂ : Set E₂) (π : E₂ → E₁) (σ : E₁ → E₂)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hbdd₁ : ∀ x ∈ S₁, 0 ≤ f₁ x) (hbdd₂ : ∀ y ∈ S₂, 0 ≤ f₂ y)
    (hπ : ∀ y ∈ S₂, π y ∈ S₁ ∧ f₁ (π y) ≤ f₂ y)
    (hσ : ∀ x ∈ S₁, σ x ∈ S₂ ∧ f₂ (σ x) = f₁ x) :
    sInf (f₁ '' S₁) = sInf (f₂ '' S₂) := by
  have hne₁ : (f₁ '' S₁).Nonempty := ⟨_, ⟨_, hS₁.some_mem, rfl⟩⟩
  have hne₂ : (f₂ '' S₂).Nonempty := ⟨_, ⟨_, hS₂.some_mem, rfl⟩⟩
  have hb₁ : BddBelow (f₁ '' S₁) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hbdd₁ x hx⟩
  have hb₂ : BddBelow (f₂ '' S₂) := ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hbdd₂ y hy⟩
  refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le hb₁ ⟨π y, (hπ y hy).1, rfl⟩).trans (hπ y hy).2
  · rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hb₂ ⟨σ x, (hσ x hx).1, rfl⟩).trans_eq (hσ x hx).2

/-- Exact optimal-value (`sInf`) equality between `l1NormNLP` and `splitL1NLP` over the
nonvanishing-voltage feasible sets. -/
theorem sInf_l1Norm_eq_sInf_splitL1 {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    sInf ((l1NormNLP net).obj ''
        {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}) =
      sInf ((splitL1NLP net).obj ''
        {y | IsSplitL1Feasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
          y.2.2.2.2.2.2}) := by
  let x₁ : TPIAPrimal ι :=
    (kclResidualReal net (fun _ ↦ 1) 0 0, kclResidualImag net (fun _ ↦ 1) 0 0, fun _ ↦ 1, 0, 0)
  have hx1 : x₁ ∈ {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} := by
    rw [mem_ofPred_eq, isL2TPIAFeasible_iff]
    exact ⟨fun i ↦ by dsimp only [x₁]; rw [voltageMagSq_apply]; norm_num, sub_self _, sub_self _⟩
  refine sInf_eq_of_retract _ _ _ _ splitToUnsplit unsplitToSplit ⟨x₁, hx1⟩
    ⟨unsplitToSplit x₁, isSplitL1Feasible_of_isL2TPIAFeasible hx1⟩
    (fun x _ ↦ by rw [l1NormNLP_obj]; exact l1NormObj_nonneg x.1 x.2.1)
    (fun y hy ↦ by
      have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hy |>.2.2.2
      rw [splitL1NLP_obj]; exact splitL1Obj_nonneg_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)
    (fun y hy ↦ ⟨isL2TPIAFeasible_of_isSplitL1Feasible hy, by
      have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hy |>.2.2.2
      rw [l1NormNLP_obj, splitL1NLP_obj]
      exact l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2⟩)
    (fun x hx ↦ ⟨isSplitL1Feasible_of_isL2TPIAFeasible hx, by
      rw [splitL1NLP_obj, l1NormNLP_obj]
      exact splitL1Obj_pos_neg_eq_l1NormObj x.1 x.2.1⟩)

/-- Exact PQ-bus optimal-value (`sInf`) equality between `l1NormPQNLP` and `splitL1PQNLP` over
the nonvanishing-voltage feasible sets. -/
theorem sInf_l1NormPQ_eq_sInf_splitL1PQ {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    sInf ((l1NormPQNLP net).obj ''
        {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2}) =
      sInf ((splitL1PQNLP net).obj ''
        {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}) := by
  let x₁ : TPIAPQPrimal ι :=
    (kclResidualReal net (fun _ ↦ 1) 0 net.reactivePower,
      kclResidualImag net (fun _ ↦ 1) 0 net.reactivePower, fun _ ↦ 1, 0)
  have hx1 : x₁ ∈ {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2} := by
    rw [mem_ofPred_eq, isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff]
    exact ⟨fun i ↦ by dsimp only [x₁]; rw [voltageMagSq_apply]; norm_num, sub_self _, sub_self _⟩
  refine sInf_eq_of_retract _ _ _ _ splitPQToUnsplit unsplitPQToSplit ⟨x₁, hx1⟩
    ⟨unsplitPQToSplit x₁, (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).2
      (isSplitL1Feasible_of_isL2TPIAFeasible ((isL2PQTPIAFeasible_iff _ _ _ _ _).1 hx1))⟩
    (fun x _ ↦ by rw [l1NormPQNLP_obj]; exact l1NormObj_nonneg x.1 x.2.1)
    (fun y hy ↦ by
      have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
        ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy)).2.2.2
      rw [splitL1PQNLP_obj]; exact splitL1Obj_nonneg_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)
    (fun y hy ↦ by
      have hy' := (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy
      have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hy' |>.2.2.2
      refine ⟨(isL2PQTPIAFeasible_iff _ _ _ _ _).2 (isL2TPIAFeasible_of_isSplitL1Feasible hy'), ?_⟩
      rw [l1NormPQNLP_obj, splitL1PQNLP_obj]
      exact l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)
    (fun x hx ↦ ⟨(isSplitL1PQFeasible_iff _ _ _ _ _ _ _).2 (isSplitL1Feasible_of_isL2TPIAFeasible
        ((isL2PQTPIAFeasible_iff _ _ _ _ _).1 hx)), by
      rw [splitL1PQNLP_obj, l1NormPQNLP_obj]
      exact splitL1Obj_pos_neg_eq_l1NormObj x.1 x.2.1⟩)

end L1Equivalence

end Papers.arxiv_2110_11244
