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

public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2103_02002.MutualInformation

/-!
# Total Correlation, Kirkwood Superposition, and Interaction Information

Formalization of total correlation $G_k$, mutual independence characterizations (bridged to
`InformationTheory.totalCorrelationReal`, `InformationTheory.multiInfo`, and
`ProbabilityTheory.iIndepFun`), the Kirkwood superposition approximation $\hat{p}$, interaction
information $J_n = (-1)^{n-1} I_n$, direct-sum entropy decomposition, and the Kullback–Leibler
identities $J_n = -D(p \Vert \hat{p})$ and $I_n = (-1)^n D(p \Vert \hat{p})$ from Sections 1 and 2
of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».subsetTotalCorrelationBits`,
  `Papers.«arxiv-2103.02002».totalCorrelationBits`,
  `Papers.«arxiv-2103.02002».paperG1Bits`,
  `Papers.«arxiv-2103.02002».subsetTotalCorrelationBits_measureReal`,
  `Papers.«arxiv-2103.02002».totalCorrelationBits_eq_zero_iff`,
  `Papers.«arxiv-2103.02002».totalCorrelationBits_eq_zero_iff_multiInfo_eq_zero`,
  `Papers.«arxiv-2103.02002».totalCorrelationBits_map_eq_zero_iff_iIndepFun`: total correlation
  $G_k$, nonnegativity, mutual independence characterizations, and bridges to
  `InformationTheory.totalCorrelationReal`, `InformationTheory.multiInfo`, and
  `ProbabilityTheory.iIndepFun`.
- `Papers.«arxiv-2103.02002».kirkwoodApprox`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits_singleton`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits_pair`,
  `Papers.«arxiv-2103.02002».subsetInteractionInfoBits_triple`,
  `Papers.«arxiv-2103.02002».interactionInfoBits`,
  `Papers.«arxiv-2103.02002».mutuallyIndependent_iff_forall_subsetMutualInfoBits_eq_zero`,
  `Papers.«arxiv-2103.02002».forall_subsetMutualInfoBits_map_eq_zero_iff_iIndepFun`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox`,
  `Papers.«arxiv-2103.02002».mutualInfoBits_eq_neg_one_pow_mul_klDivBits_kirkwoodApprox`:
  Kirkwood superposition approximation $\hat{p}$, interaction information $J_n = (-1)^{n-1} I_n$
  with low-order identities ($J_1 = H_1$, $J_2 = -I_2$, $J_3 = I_3$), vanishing of all
  $2^n - n - 1$ higher-order co-informations $I_S$ ($1 < |S| \le n$), direct-sum entropy
  decomposition, and the exact Kullback–Leibler divergence identities $J_n = -D(p \Vert \hat{p})$
  and $I_n = (-1)^n D(p \Vert \hat{p})$.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 1 (Introduction, lines 46–50): `subsetTotalCorrelationBits`, `totalCorrelationBits`,
  `paperG1Bits`, `totalCorrelationBits_eq_zero_iff`,
  `totalCorrelationBits_map_eq_zero_iff_iIndepFun`,
  `mutuallyIndependent_iff_forall_subsetMutualInfoBits_eq_zero`,
  `forall_subsetMutualInfoBits_map_eq_zero_iff_iIndepFun`, `card_subsets_card_gt_one`.
- Section 2, `\label{Kirkwood1935}`, `\label{Kirkwood3}`, `\label{interaction information}`,
  `\label{Alternated sums of interaction_information}` (lines 81–98): `kirkwoodApprox`,
  `kirkwoodApprox_eq_level_prod`, `kirkwoodApprox_fin_three`, `subsetInteractionInfoBits`,
  `subsetInteractionInfoBits_singleton`, `subsetInteractionInfoBits_pair`,
  `subsetInteractionInfoBits_triple`, `interactionInfoBits`, `subsetInteractionInfoBits_eq_sum`,
  `subsetInteractionInfoBits_eq_alternating_sum`,
  `subsetEntropyBits_eq_sum_subsetInteractionInfoBits_of_nonempty`,
  `subsetEntropyBits_eq_sum_subsetInteractionInfoBits`,
  `subsetEntropyBits_fin_three_eq_sum_interaction`,
  `interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox`,
  `mutualInfoBits_eq_neg_one_pow_mul_klDivBits_kirkwoodApprox`,
  `interactionInfoBits_eq_zero_iff_eq_kirkwoodApprox_of_isProbDist`.
- Section 4, Remark (line 239, classical positivity of $I_1, I_2$ and nonpositivity of $J_2$):
  `subsetMutualInfoBits_singleton_nonneg`,
  `subsetMutualInfoBits_pair_eq_subsetTotalCorrelationBits`,
  `subsetMutualInfoBits_pair_nonneg`, `subsetInteractionInfoBits_singleton_nonneg`,
  `subsetInteractionInfoBits_pair_nonpos`.

## Formalization Notes

In Section 2 (lines 89–93), the paper defines $J_n = (-1)^{n-1} I_n$ and
$D(p \Vert q) = c \sum_x p(x) \ln(q(x)/p(x))$ with $c = -1/\ln 2 < 0$. Under these sign
conventions, the exact identities are $J_n = -D(p \Vert \hat{p})$ and
$I_n = (-1)^n D(p \Vert \hat{p})$ (see `Papers/arxiv-2103.02002/README.md`,
`## Formalization Notes`). In Section 1 (line 46), the range of higher-order co-informations
characterizing mutual independence among $n$ variables is $1 < |S| \le n$ (which has cardinality
$2^n - n - 1$), whereas the text prints $1 < k < n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Total Correlation $G_k$ and Mutual Independence -/

section TotalCorrelation

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Coordinate-subset total correlation in bits
$G(X_T; p) = \sum_{i \in T} H(X_{\{i\}}; p) - H(X_T; p)$. -/
@[expose] def subsetTotalCorrelationBits (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) : ℝ :=
  (∑ i ∈ T, subsetEntropyBits p {i}) - subsetEntropyBits p T

/-- Definitional unfolding of `subsetTotalCorrelationBits`. -/
lemma subsetTotalCorrelationBits_def (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) :
    subsetTotalCorrelationBits p T =
      (∑ i ∈ T, subsetEntropyBits p {i}) - subsetEntropyBits p T := rfl

/-- Full-system total correlation in bits $G_n(p) = G(X_{\mathrm{univ}}; p)$. -/
@[expose] def totalCorrelationBits (p : (∀ i : ι, X i) → ℝ) : ℝ :=
  subsetTotalCorrelationBits p Finset.univ

/-- Definitional unfolding of `totalCorrelationBits`. -/
lemma totalCorrelationBits_def (p : (∀ i : ι, X i) → ℝ) :
    totalCorrelationBits p = subsetTotalCorrelationBits p Finset.univ := rfl

/-- The $k = 1$ convention $G_1(X_i; p) = H_1(X_i; p)$. -/
@[expose] def paperG1Bits (p : (∀ i : ι, X i) → ℝ) (i : ι) : ℝ := subsetEntropyBits p {i}

/-- Definitional unfolding of `paperG1Bits`. -/
lemma paperG1Bits_def (p : (∀ i : ι, X i) → ℝ) (i : ι) :
    paperG1Bits p i = subsetEntropyBits p {i} := rfl

/-- Bridge between `subsetTotalCorrelationBits` of singleton masses and
`InformationTheory.totalCorrelationReal`. -/
theorem subsetTotalCorrelationBits_measureReal
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : ι, X i)) [IsFiniteMeasure μ] (T : Finset ι) :
    subsetTotalCorrelationBits (fun x ↦ μ.real {x}) T =
      InformationTheory.totalCorrelationReal μ T / Real.log 2 := by
  rw [subsetTotalCorrelationBits_def, InformationTheory.totalCorrelationReal_eq_polymatroidTC,
    InformationTheory.polymatroidTC_def, sub_div, Finset.sum_div]
  simp_rw [subsetEntropyBits_measureReal]

/-- **Subadditivity of subset entropy / nonnegativity of subset total correlation**:
`0 ≤ subsetTotalCorrelationBits p T`. -/
theorem subsetTotalCorrelationBits_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    (T : Finset ι) : 0 ≤ subsetTotalCorrelationBits p T := by
  rw [subsetTotalCorrelationBits_def, sub_nonneg]
  induction T using Finset.induction_on with
  | empty => simp [subsetEntropyBits_empty hp]
  | @insert a T ha ih =>
    have hsub := subsetEntropyBits_submodular hp {a} T
    have hunion : {a} ∪ T = insert a T := by simp
    have hinter : {a} ∩ T = ∅ := Finset.singleton_inter_of_notMem ha
    rw [hunion, hinter, subsetEntropyBits_empty hp, add_zero] at hsub
    rw [Finset.sum_insert ha]; linarith

/-- Nonnegativity of full-system total correlation `totalCorrelationBits p`. -/
theorem totalCorrelationBits_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    0 ≤ totalCorrelationBits p := subsetTotalCorrelationBits_nonneg hp Finset.univ

/-- **Kullback–Leibler divergence representation of total correlation**:
$G_n(p) = D\left(p \;\middle\Vert\; \prod_{i \in \iota} p_{\{i\}}\right)$. -/
theorem totalCorrelationBits_eq_klDivBits {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    totalCorrelationBits p =
      klDivBits p (fun x ↦ ∏ i : ι, marginalProb p {i} (Finset.restrict {i} x)) := by
  rw [totalCorrelationBits_def, subsetTotalCorrelationBits_def, klDivBits_def]
  simp_rw [subsetEntropyBits_eq_infoConst_sum_full, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_sub]; congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [marginalProb_univ]
  by_cases hpx : p x = 0
  · simp [hpx]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpx h)]
    have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hmarg_ne : ∀ i : ι, marginalProb p {i} (Finset.restrict {i} x) ≠ 0 := fun i ↦
      (marginalProb_pos_of_pos hp hp_pos {i}).1.ne'
    have hprod_ne : (∏ i : ι, marginalProb p {i} (Finset.restrict {i} x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hmarg_ne i
    rw [Real.log_div hprod_ne hpx, Real.log_prod fun i _ ↦ hmarg_ne i, mul_sub, Finset.mul_sum]

/-- The product of singleton marginals `fun x ↦ ∏ i, marginalProb p {i} (Finset.restrict {i} x)`
of a probability distribution `p` is itself a probability distribution. -/
theorem isProbDist_prod_singleton_marginalProb {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    IsProbDist (fun x ↦ ∏ i : ι, marginalProb p {i} (Finset.restrict {i} x)) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦
    marginalProb_nonneg hp.nonneg {i} _, ?_⟩
  let g : ∀ i : ι, X i → ℝ := fun i a ↦ ∑ y : (∀ j : ι, X j) with y i = a, p y
  have hmarg_eq : ∀ (x : ∀ i : ι, X i) (i : ι),
      marginalProb p {i} (Finset.restrict {i} x) = g i (x i) :=
    fun x i ↦ by
      rw [marginalProb_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ congrFun h ⟨i, Finset.mem_singleton_self i⟩,
        fun h ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; exact h⟩
  have hsum_g : ∀ i : ι, ∑ a : X i, g i a = 1 := fun i ↦
    (Finset.sum_fiberwise_of_maps_to (g := fun y : ∀ j : ι, X j ↦ y i)
      (fun _ _ ↦ Finset.mem_univ _) p).trans hp.sum_eq_one
  simp_rw [hmarg_eq]; rw [← Fintype.prod_sum g]
  exact Finset.prod_eq_one fun i _ ↦ hsum_g i

/-- **Mutual independence characterization of total correlation**: for any probability distribution
`p`, `totalCorrelationBits p = 0` if and only if `p` factors as the product of its 1-marginals
$p(x) = \prod_{i \in \iota} p_{\{i\}}(x_i)$ for all $x$. -/
theorem totalCorrelationBits_eq_zero_iff {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    totalCorrelationBits p = 0 ↔
      ∀ x : (∀ i : ι, X i),
        p x = ∏ i : ι, marginalProb p {i} (Finset.restrict {i} x) := by
  have hsupp : ∀ x, p x ≠ 0 →
      (∏ i : ι, marginalProb p {i} (Finset.restrict {i} x)) ≠ 0 :=
    fun x hpx ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (marginalProb_pos_of_pos hp.nonneg (lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)) {i}).1.ne'
  rw [totalCorrelationBits_eq_klDivBits hp.nonneg,
    klDivBits_eq_zero_iff hp (isProbDist_prod_singleton_marginalProb hp) hsupp, funext_iff]

/-- Bridge between `totalCorrelationBits` of a probability measure `μ` on `∀ i : ι, X i` and
`InformationTheory.multiInfo μ`. -/
theorem totalCorrelationBits_eq_zero_iff_multiInfo_eq_zero
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : ι, X i)) [IsProbabilityMeasure μ] :
    totalCorrelationBits (fun x ↦ μ.real {x}) = 0 ↔ InformationTheory.multiInfo μ = 0 := by
  classical
  have hp : IsProbDist (fun x ↦ μ.real {x}) := isProbDist_measureReal μ
  rw [totalCorrelationBits_eq_zero_iff hp, InformationTheory.multiInfo_eq_zero_iff]
  have hmarg : ∀ (x : ∀ i : ι, X i) (i : ι),
      marginalProb (fun y ↦ μ.real {y}) {i} (Finset.restrict {i} x) =
        (μ.map (Function.eval i)).real {x i} := fun x i ↦ by
    rw [marginalProb_def, Measure.real,
      Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (x i))]
    have hpre : Function.eval i ⁻¹' ({x i} : Set (X i)) =
        ((Finset.univ.filter fun y : (∀ j : ι, X j) ↦ Finset.restrict {i} y =
          Finset.restrict {i} x : Finset (∀ j : ι, X j)) : Set (∀ j : ι, X j)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; exact h,
        fun h ↦ congrFun h ⟨i, Finset.mem_singleton_self i⟩⟩
    rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl
  simp_rw [hmarg]
  have hpi_real : ∀ x : (∀ i : ι, X i),
      (∏ i : ι, (μ.map (Function.eval i)).real {x i}) =
        (Measure.pi fun i ↦ μ.map (Function.eval i)).real {x} := fun x ↦ by
    have hset : ({x} : Set (∀ i : ι, X i)) = Set.univ.pi fun i ↦ {x i} := by
      ext y; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  simp_rw [hpi_real]
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [← h]⟩
  ext s _
  have hs : s = ((Finset.univ.filter (· ∈ s) : Finset (∀ i : ι, X i)) : Set (∀ i : ι, X i)) := by
    ext x; simp
  rw [hs, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi fun i ↦ μ.map (Function.eval i)) {x})]
  exact congrArg ENNReal.ofReal (h x)

/-- **Measure-theoretic mutual independence bridge for total correlation**: for a family of
a.e.-measurable random variables `Y : ∀ i : ι, Ω → X i` on a probability space `(Ω, P)`, the total
correlation of their joint pushforward distribution vanishes if and only if the family `Y` is
mutually independent (`ProbabilityTheory.iIndepFun Y P`). -/
theorem totalCorrelationBits_map_eq_zero_iff_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {Y : ∀ i : ι, Ω → X i} (hY : ∀ i, AEMeasurable (Y i) P) :
    totalCorrelationBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) = 0 ↔ iIndepFun Y P := by
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval hY)).mpr inferInstance
  rw [totalCorrelationBits_eq_zero_iff_multiInfo_eq_zero,
    InformationTheory.multiInfo_map_eq_zero_iff_iIndepFun hY]

omit [DecidableEq ι] in
/-- The number of subsets `S : Finset ι` with `1 < S.card` equals `2 ^ |ι| - |ι| - 1`. -/
theorem card_subsets_card_gt_one :
    ((Finset.univ : Finset ι).powerset.filter (fun S : Finset ι ↦ 1 < S.card)).card =
      2 ^ Fintype.card ι - Fintype.card ι - 1 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι).powerset)
    (fun S : Finset ι ↦ 1 < S.card)
  have hle1 : ((Finset.univ : Finset ι).powerset.filter (fun S : Finset ι ↦ ¬ 1 < S.card)) =
      insert ∅ (Finset.univ.image (fun i : ι ↦ ({i} : Finset ι))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, not_lt]
    constructor
    · intro hle
      interval_cases hcard : S.card
      · exact Or.inl (Finset.card_eq_zero.mp hcard)
      · rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩; exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  have hnotmem : (∅ : Finset ι) ∉ Finset.univ.image (fun i : ι ↦ ({i} : Finset ι)) := by
    simp [Finset.singleton_ne_empty]
  rw [hle1, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_powerset,
    Finset.card_univ] at hsplit
  omega

end TotalCorrelation

/-! ### Part 2: Kirkwood Superposition Approximation $\hat{p}$ and Interaction Information $J_n$ -/

section KirkwoodAndInteractionInformation

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The **Kirkwood superposition approximation** $\hat{p}(x)$ on `∀ i : ι, X i` of dimension
$n = |\iota|$, defined as the ratio of the product of proper non-empty marginals $p_S(x_S)$ with
$n - |S|$ odd to the product of proper non-empty marginals $p_S(x_S)$ with $n - |S|$ even. -/
@[expose] def kirkwoodApprox (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) : ℝ :=
  (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
      S ≠ Finset.univ ∧ Odd (Fintype.card ι - S.card),
      marginalProb p S (S.restrict x)) /
  (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
      S ≠ Finset.univ ∧ Even (Fintype.card ι - S.card),
      marginalProb p S (S.restrict x))

/-- Definitional unfolding of `kirkwoodApprox`. -/
lemma kirkwoodApprox_def (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) :
    kirkwoodApprox p x =
      (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
          S ≠ Finset.univ ∧ Odd (Fintype.card ι - S.card),
          marginalProb p S (S.restrict x)) /
      (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
          S ≠ Finset.univ ∧ Even (Fintype.card ι - S.card),
          marginalProb p S (S.restrict x)) := rfl

/-- If `p` is pointwise nonnegative, then `kirkwoodApprox p` is pointwise nonnegative. -/
theorem kirkwoodApprox_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : ∀ i : ι, X i) : 0 ≤ kirkwoodApprox p x :=
  div_nonneg (Finset.prod_nonneg fun S _ ↦ marginalProb_nonneg hp S _)
    (Finset.prod_nonneg fun S _ ↦ marginalProb_nonneg hp S _)

/-- If `p` is pointwise nonnegative and `0 < p x`, then `0 < kirkwoodApprox p x`. -/
theorem kirkwoodApprox_pos_of_pos {p : (∀ i : ι, X i) → ℝ} (hp : ∀ y, 0 ≤ p y)
    {x : ∀ i : ι, X i} (hpx : 0 < p x) : 0 < kirkwoodApprox p x :=
  div_pos (Finset.prod_pos fun S _ ↦ (marginalProb_pos_of_pos hp hpx S).1)
    (Finset.prod_pos fun S _ ↦ (marginalProb_pos_of_pos hp hpx S).1)

/-- **Level-grouped product representation of the Kirkwood superposition approximation**:
$$\hat{p}(x) = \prod_{k = 1}^{n - 1}
  \left(\prod_{S \subseteq \mathrm{univ},\ |S| = n - k} p_S(x_S)\right)^{(-1)^{k-1}}.$$ -/
theorem kirkwoodApprox_eq_level_prod (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) :
    kirkwoodApprox p x =
      ∏ k ∈ Finset.Icc 1 (Fintype.card ι - 1),
        (∏ S ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - k),
          marginalProb p S (S.restrict x)) ^ ((-1 : ℤ) ^ (k - 1)) := by
  let P0 : Finset (Finset ι) :=
    ((Finset.univ : Finset ι).powerset.erase ∅).filter (fun S ↦ S ≠ Finset.univ)
  have hmaps : ∀ S ∈ P0, Fintype.card ι - S.card ∈ Finset.Icc 1 (Fintype.card ι - 1) :=
    fun S hS ↦ by
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).1
      have hSuniv : S ≠ Finset.univ := (Finset.mem_filter.mp hS).2
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hlt : S.card < Fintype.card ι :=
        lt_of_le_of_ne (Finset.card_le_univ S) fun hEq ↦ hSuniv (Finset.eq_univ_of_card S hEq)
      rw [Finset.mem_Icc]; omega
  have hfiber : ∀ k ∈ Finset.Icc 1 (Fintype.card ι - 1),
      P0.filter (fun S ↦ Fintype.card ι - S.card = k) =
        (Finset.univ : Finset ι).powersetCard (Fintype.card ι - k) := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    ext S
    have hle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    simp only [P0, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.subset_univ, and_true, Finset.mem_powersetCard, true_and]
    refine ⟨fun ⟨⟨_, _⟩, hsub⟩ ↦ by omega, fun hcard ↦ ⟨⟨?_, ?_⟩, by omega⟩⟩
    · rintro rfl; simp only [Finset.card_empty] at hcard; omega
    · intro hEq; rw [hEq, Finset.card_univ] at hcard; omega
  have hnum_eq : ((Finset.univ : Finset ι).powerset.erase ∅).filter
      (fun S ↦ S ≠ Finset.univ ∧ Odd (Fintype.card ι - S.card)) =
      P0.filter (fun S ↦ Odd (Fintype.card ι - S.card)) := by ext S; simp [P0, and_assoc]
  have hden_eq : ((Finset.univ : Finset ι).powerset.erase ∅).filter
      (fun S ↦ S ≠ Finset.univ ∧ Even (Fintype.card ι - S.card)) =
      P0.filter (fun S ↦ Even (Fintype.card ι - S.card)) := by ext S; simp [P0, and_assoc]
  rw [kirkwoodApprox_def, hnum_eq, hden_eq]
  have hnum_fib : (∏ S ∈ P0 with Odd (Fintype.card ι - S.card),
      marginalProb p S (S.restrict x)) =
      ∏ k ∈ Finset.Icc 1 (Fintype.card ι - 1) with Odd k,
        ∏ S ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - k),
          marginalProb p S (S.restrict x) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun S : Finset ι ↦ Fintype.card ι - S.card)
      (t := (Finset.Icc 1 (Fintype.card ι - 1)).filter Odd)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨hmaps S (Finset.mem_filter.mp hS).1,
        (Finset.mem_filter.mp hS).2⟩)]
    refine Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    rw [← hfiber k (Finset.mem_filter.mp hk).1]; ext S; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hS, _⟩, hEq⟩ ↦ ⟨hS, hEq⟩,
      fun ⟨hS, hEq⟩ ↦ ⟨⟨hS, hEq.symm ▸ (Finset.mem_filter.mp hk).2⟩, hEq⟩⟩
  have hden_fib : (∏ S ∈ P0 with Even (Fintype.card ι - S.card),
      marginalProb p S (S.restrict x)) =
      ∏ k ∈ Finset.Icc 1 (Fintype.card ι - 1) with Even k,
        ∏ S ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - k),
          marginalProb p S (S.restrict x) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun S : Finset ι ↦ Fintype.card ι - S.card)
      (t := (Finset.Icc 1 (Fintype.card ι - 1)).filter Even)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨hmaps S (Finset.mem_filter.mp hS).1,
        (Finset.mem_filter.mp hS).2⟩)]
    refine Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    rw [← hfiber k (Finset.mem_filter.mp hk).1]; ext S; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hS, _⟩, hEq⟩ ↦ ⟨hS, hEq⟩,
      fun ⟨hS, hEq⟩ ↦ ⟨⟨hS, hEq.symm ▸ (Finset.mem_filter.mp hk).2⟩, hEq⟩⟩
  rw [hnum_fib, hden_fib, div_eq_mul_inv, ← Finset.prod_inv_distrib,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (Fintype.card ι - 1)) Odd]
  have hnot_odd : (Finset.Icc 1 (Fintype.card ι - 1)).filter (fun k ↦ ¬ Odd k) =
      (Finset.Icc 1 (Fintype.card ι - 1)).filter Even :=
    Finset.filter_congr fun k _ ↦ Nat.not_odd_iff_even
  rw [hnot_odd]; congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rcases (Finset.mem_filter.mp hk).2 with ⟨m, hm⟩
    have hev : Even (k - 1) := ⟨m, by omega⟩
    rw [hev.neg_one_pow, zpow_one]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    rcases (Finset.mem_filter.mp hk).2 with ⟨m, hm⟩
    have hodd : Odd (k - 1) := ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow, zpow_neg_one]

/-- Explicit $n = 3$ formula for the Kirkwood superposition approximation on `Fin 3`:
$$\hat{p}(x_0, x_1, x_2) =
  \frac{p_{\{0,1\}}(x) p_{\{0,2\}}(x) p_{\{1,2\}}(x)}{p_{\{0\}}(x) p_{\{1\}}(x) p_{\{2\}}(x)}.$$ -/
theorem kirkwoodApprox_fin_three {Y : Fin 3 → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (p : (∀ i : Fin 3, Y i) → ℝ) (x : ∀ i : Fin 3, Y i) :
    kirkwoodApprox p x =
      (marginalProb p {0, 1} (Finset.restrict {0, 1} x) *
       marginalProb p {0, 2} (Finset.restrict {0, 2} x) *
       marginalProb p {1, 2} (Finset.restrict {1, 2} x)) /
      (marginalProb p {0} (Finset.restrict {0} x) *
       marginalProb p {1} (Finset.restrict {1} x) *
       marginalProb p {2} (Finset.restrict {2} x)) := by
  have hnum : (((Finset.univ : Finset (Fin 3)).powerset.erase ∅).filter
      (fun S : Finset (Fin 3) ↦ S ≠ Finset.univ ∧ Odd (Fintype.card (Fin 3) - S.card))) =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hden : (((Finset.univ : Finset (Fin 3)).powerset.erase ∅).filter
      (fun S : Finset (Fin 3) ↦ S ≠ Finset.univ ∧ Even (Fintype.card (Fin 3) - S.card))) =
      {{0}, {1}, {2}} := by decide
  rw [kirkwoodApprox_def, hnum, hden,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc, mul_assoc]

/-- Subset interaction information in bits $J(X_T; p) = (-1)^{|T|-1} I(X_T; p)$. -/
@[expose] def subsetInteractionInfoBits (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) : ℝ :=
  (-1 : ℝ) ^ (T.card - 1) * subsetMutualInfoBits p T

/-- Definitional unfolding of `subsetInteractionInfoBits`. -/
lemma subsetInteractionInfoBits_def (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) :
    subsetInteractionInfoBits p T = (-1 : ℝ) ^ (T.card - 1) * subsetMutualInfoBits p T := rfl

/-- On a singleton `{i}`, interaction information coincides with the marginal entropy
$J_1(X_i; p) = H_1(X_i; p)$. -/
@[simp, grind =]
theorem subsetInteractionInfoBits_singleton (p : (∀ i : ι, X i) → ℝ) (i : ι) :
    subsetInteractionInfoBits p {i} = subsetEntropyBits p {i} := by
  simp [subsetInteractionInfoBits_def]

/-- On a pair `{i, j}` with `i ≠ j`, interaction information equals the negation of pairwise
mutual information: $J_2(X_i; X_j; p) = -I_2(X_i; X_j; p)$. -/
theorem subsetInteractionInfoBits_pair (p : (∀ i : ι, X i) → ℝ) {i j : ι} (hij : i ≠ j) :
    subsetInteractionInfoBits p {i, j} = -subsetMutualInfoBits p {i, j} := by
  rw [subsetInteractionInfoBits_def, Finset.card_pair hij,
    show (-1 : ℝ) ^ (2 - 1) = -1 by norm_num, neg_one_mul]

/-- On a triple `{i, j, k}` of pairwise distinct coordinates, interaction information coincides
with 3-way co-information: $J_3(X_i; X_j; X_k; p) = I_3(X_i; X_j; X_k; p)$. -/
theorem subsetInteractionInfoBits_triple (p : (∀ i : ι, X i) → ℝ) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    subsetInteractionInfoBits p {i, j, k} = subsetMutualInfoBits p {i, j, k} := by
  have hi_not : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
  have hcard3 : ({i, j, k} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjk]
  rw [subsetInteractionInfoBits_def, hcard3, show (-1 : ℝ) ^ (3 - 1) = 1 by norm_num, one_mul]

/-- Full-system interaction information in bits
$J_n(p) = J(X_{\mathrm{univ}}; p) = (-1)^{n-1} I_n(p)$. -/
def interactionInfoBits (p : (∀ i : ι, X i) → ℝ) : ℝ :=
  subsetInteractionInfoBits p Finset.univ

/-- Definitional unfolding of `interactionInfoBits`. -/
lemma interactionInfoBits_def (p : (∀ i : ι, X i) → ℝ) :
    interactionInfoBits p = subsetInteractionInfoBits p Finset.univ := by rfl

attribute [irreducible] interactionInfoBits

/-- Relation $J_n(p) = (-1)^{n-1} I_n(p)$ between interaction information and co-information. -/
theorem interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits (p : (∀ i : ι, X i) → ℝ) :
    interactionInfoBits p = (-1 : ℝ) ^ (Fintype.card ι - 1) * mutualInfoBits p := by
  simp [interactionInfoBits_def, subsetInteractionInfoBits_def, mutualInfoBits_def]

/-- **Alternating-sum formula for subset interaction information**:
$J(X_T; p) = \sum_{\emptyset \ne S \subseteq T} (-1)^{|T| - |S|} H(X_S; p)$. -/
theorem subsetInteractionInfoBits_eq_sum (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) :
    subsetInteractionInfoBits p T =
      ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (T.card - S.card) * subsetEntropyBits p S := by
  rw [subsetInteractionInfoBits_def, subsetMutualInfoBits_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have h1 : 1 ≤ S.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
  have hle : S.card ≤ T.card :=
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS))
  rw [← mul_assoc]; congr 1
  have hsum : (T.card - 1) + (S.card - 1) = (T.card - S.card) + 2 * (S.card - 1) := by omega
  rw [← pow_add, hsum, pow_add, (even_two_mul (S.card - 1)).neg_one_pow, mul_one]

/-- **Level-grouped alternating sum for subset interaction information**:
$J(X_T; p) = \sum_{i = 1}^{|T|} (-1)^{|T| - i} \sum_{S \subseteq T,\ |S| = i} H(X_S; p)$. -/
theorem subsetInteractionInfoBits_eq_alternating_sum (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) :
    subsetInteractionInfoBits p T =
      ∑ i ∈ Finset.Icc 1 T.card,
        (-1 : ℝ) ^ (T.card - i) * ∑ S ∈ T.powersetCard i, subsetEntropyBits p S := by
  rw [subsetInteractionInfoBits_eq_sum]
  exact sum_powerset_erase_empty_eq_sum_Icc_powersetCard (fun i ↦ (-1 : ℝ) ^ (T.card - i))
    (subsetEntropyBits p) T

/-- **Direct-sum entropy decomposition into interaction informations** for any nonempty subset `T`:
$H(X_T; p) = \sum_{\emptyset \ne S \subseteq T} J(X_S; p)$. -/
theorem subsetEntropyBits_eq_sum_subsetInteractionInfoBits_of_nonempty
    (p : (∀ i : ι, X i) → ℝ) {T : Finset ι} (hT : T.Nonempty) :
    subsetEntropyBits p T =
      ∑ S ∈ T.powerset.erase ∅, subsetInteractionInfoBits p S :=
  subsetEntropyBits_eq_alternating_sum_mutualInfo_of_nonempty p hT

/-- **Direct-sum entropy decomposition into interaction informations** for any probability
distribution `p` and any coordinate subset `T : Finset ι`. -/
theorem subsetEntropyBits_eq_sum_subsetInteractionInfoBits
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (T : Finset ι) :
    subsetEntropyBits p T =
      ∑ S ∈ T.powerset.erase ∅, subsetInteractionInfoBits p S :=
  subsetEntropyBits_eq_alternating_sum_mutualInfo hp T

/-- **Mutual independence characterization via vanishing of all higher-order co-informations**: for
any probability distribution `p` on `∀ i : ι, X i`, `p` factors as the product of its singleton
marginals if and only if `subsetMutualInfoBits p S = 0` for all subsets `S : Finset ι` with
`1 < S.card`. -/
theorem mutuallyIndependent_iff_forall_subsetMutualInfoBits_eq_zero
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    (∀ x : (∀ i : ι, X i),
        p x = ∏ i : ι, marginalProb p {i} (Finset.restrict {i} x)) ↔
      ∀ S : Finset ι, 1 < S.card → subsetMutualInfoBits p S = 0 := by
  constructor
  · intro hind S hS
    have hH_add : ∀ U : Finset ι, subsetEntropyBits p U = ∑ i ∈ U, subsetEntropyBits p {i} := by
      intro U
      have hU_zero : subsetTotalCorrelationBits p U = 0 := by
        have htot : totalCorrelationBits p = 0 := (totalCorrelationBits_eq_zero_iff hp).mpr hind
        have h1 : 0 ≤ subsetTotalCorrelationBits p U := subsetTotalCorrelationBits_nonneg hp U
        have h2 : 0 ≤ subsetTotalCorrelationBits p Uᶜ := subsetTotalCorrelationBits_nonneg hp Uᶜ
        have hsub := subsetEntropyBits_submodular hp U Uᶜ
        have hunion : U ∪ Uᶜ = Finset.univ := Finset.union_compl U
        have hinter : U ∩ Uᶜ = ∅ := Finset.inter_compl U
        rw [hunion, hinter, subsetEntropyBits_empty hp, add_zero] at hsub
        have hsum_split : (∑ i ∈ U, subsetEntropyBits p {i}) +
            (∑ i ∈ Uᶜ, subsetEntropyBits p {i}) = ∑ i : ι, subsetEntropyBits p {i} :=
          Finset.sum_add_sum_compl U (fun i ↦ subsetEntropyBits p {i})
        rw [totalCorrelationBits_def, subsetTotalCorrelationBits_def] at htot
        rw [subsetTotalCorrelationBits_def] at h1 h2 ⊢
        linarith
      rw [subsetTotalCorrelationBits_def] at hU_zero; linarith
    rw [subsetMutualInfoBits_def]
    have hcongr : ∀ U ∈ S.powerset.erase ∅,
        (-1 : ℝ) ^ (U.card - 1) * subsetEntropyBits p U =
          ∑ i ∈ S, if i ∈ U then (-1 : ℝ) ^ (U.card - 1) * subsetEntropyBits p {i} else 0 := by
      intro U hU
      have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU)
      rw [hH_add U, Finset.mul_sum,
        ← Finset.sum_subset hUS (fun i _ hiU ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hiU h))]
      exact Finset.sum_congr rfl fun i hiU ↦ (ite_eq_left_iff.mpr fun h ↦ False.elim (h hiU)).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hiS ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : (∑ U ∈ S.powerset.erase ∅ with i ∈ U, (-1 : ℝ) ^ (U.card - 1)) =
        ∑ W ∈ (S.erase i).powerset, (-1 : ℝ) ^ W.card := by
      refine Finset.sum_bij' (fun U _ ↦ U.erase i) (fun W _ ↦ insert i W) ?_ ?_ ?_ ?_ ?_
      · intro U hU; rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase i
          (Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hU).1))
      · intro W hW
        have hWS : W ⊆ S := (Finset.mem_powerset.mp hW).trans (Finset.erase_subset i S)
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.insert_ne_empty i W,
          Finset.mem_powerset.mpr (Finset.insert_subset hiS hWS)⟩, Finset.mem_insert_self i W⟩
      · intro U hU; exact Finset.insert_erase (Finset.mem_filter.mp hU).2
      · intro W hW
        have hiW : i ∉ W := fun h ↦ (Finset.notMem_erase i S) (Finset.mem_powerset.mp hW h)
        exact Finset.erase_insert hiW
      · intro U hU; rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hU).2]
    have herase_ne : S.erase i ≠ ∅ := by
      intro h0; have hcard := Finset.card_erase_of_mem hiS
      rw [h0, Finset.card_empty] at hcard; omega
    rw [hbij, sum_powerset_neg_one_pow_card (S.erase i),
      ite_eq_right_iff.mpr fun h ↦ False.elim (herase_ne h), zero_mul]
  · intro hall
    rw [← totalCorrelationBits_eq_zero_iff hp, totalCorrelationBits_def,
      subsetTotalCorrelationBits_def, subsetEntropyBits_eq_sum_subsetInteractionInfoBits hp]
    have hsub : Finset.univ.image (fun i : ι ↦ ({i} : Finset ι)) ⊆
        (Finset.univ : Finset ι).powerset.erase ∅ := by
      intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i,
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij)]
      have heq : (∑ i : ι, subsetInteractionInfoBits p {i}) =
          ∑ i : ι, subsetEntropyBits p {i} :=
        Finset.sum_congr rfl fun i _ ↦ by simp [subsetInteractionInfoBits_def]
      rw [heq, sub_self]
    · intro S hS hnot
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hgt1 : 1 < S.card := lt_of_le_of_ne h1 fun hcard1 ↦ hnot <| by
        rcases Finset.card_eq_one.mp hcard1.symm with ⟨i, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [subsetInteractionInfoBits_def, hall S hgt1, mul_zero]

/-- **Measure-theoretic mutual independence bridge via higher-order co-informations**: for a family
of a.e.-measurable random variables `Y : ∀ i : ι, Ω → X i` on a probability space `(Ω, P)`, all
higher-order subset co-informations (`1 < S.card`) of their joint pushforward distribution vanish
if and only if the family `Y` is mutually independent (`ProbabilityTheory.iIndepFun Y P`). -/
theorem forall_subsetMutualInfoBits_map_eq_zero_iff_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {Y : ∀ i : ι, Ω → X i} (hY : ∀ i, AEMeasurable (Y i) P) :
    (∀ S : Finset ι, 1 < S.card →
      subsetMutualInfoBits (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) S = 0) ↔
      iIndepFun Y P := by
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval hY)).mpr inferInstance
  have hp : IsProbDist (fun x ↦ (P.map fun ω i ↦ Y i ω).real {x}) :=
    isProbDist_measureReal (P.map fun ω i ↦ Y i ω)
  rw [← mutuallyIndependent_iff_forall_subsetMutualInfoBits_eq_zero hp,
    ← totalCorrelationBits_eq_zero_iff hp,
    totalCorrelationBits_map_eq_zero_iff_iIndepFun hY]

/-- Explicit $n = 3$ direct-sum recovery of 3-variable joint entropy from interaction informations
on `Fin 3`:
$H_3 = J(\{0\}) + J(\{1\}) + J(\{2\}) + J(\{0,1\}) + J(\{0,2\}) + J(\{1,2\}) + J(\{0,1,2\})$. -/
theorem subsetEntropyBits_fin_three_eq_sum_interaction {Y : Fin 3 → Type*}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (p : (∀ i : Fin 3, Y i) → ℝ) :
    subsetEntropyBits p Finset.univ =
      subsetInteractionInfoBits p {0} + subsetInteractionInfoBits p {1} +
      subsetInteractionInfoBits p {2} + subsetInteractionInfoBits p {0, 1} +
      subsetInteractionInfoBits p {0, 2} + subsetInteractionInfoBits p {1, 2} +
      subsetInteractionInfoBits p {0, 1, 2} := by
  rw [subsetEntropyBits_eq_sum_subsetInteractionInfoBits_of_nonempty p Finset.univ_nonempty]
  have hset : ((Finset.univ : Finset (Fin 3)).powerset.erase ∅) =
      {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- **Kullback–Leibler divergence identity for interaction information against the Kirkwood
superposition approximation**: on a nonempty coordinate index set `ι` and for any pointwise
nonnegative weight function `p`, $J_n(p) = -D(p \Vert \hat{p})$. -/
theorem interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    interactionInfoBits p = -klDivBits p (kirkwoodApprox p) := by
  set n := Fintype.card ι
  have hterm : ∀ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      (-1 : ℝ) ^ ((Finset.univ : Finset ι).card - S.card) * subsetEntropyBits p S =
        infoConst * ∑ x : (∀ i : ι, X i),
          (-1 : ℝ) ^ (n - S.card) * (p x * Real.log (marginalProb p S (S.restrict x))) := by
    intro S _
    rw [Finset.card_univ, subsetEntropyBits_eq_infoConst_sum_full, ← mul_assoc,
      mul_comm _ infoConst, mul_assoc, Finset.mul_sum]
  rw [interactionInfoBits_def, subsetInteractionInfoBits_eq_sum, Finset.sum_congr rfl hterm,
    ← Finset.mul_sum, Finset.sum_comm, klDivBits_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpx h)]
    have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hmarg_ne : ∀ S : Finset ι, marginalProb p S (S.restrict x) ≠ 0 := fun S ↦
      (marginalProb_pos_of_pos hp hp_pos S).1.ne'
    have huniv_mem : (Finset.univ : Finset ι) ∈ (Finset.univ : Finset ι).powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty,
        Finset.mem_powerset.mpr Finset.Subset.rfl⟩
    rw [← Finset.insert_erase huniv_mem, Finset.sum_insert (Finset.notMem_erase Finset.univ _)]
    have herase_eq : ((Finset.univ : Finset ι).powerset.erase ∅).erase Finset.univ =
        ((Finset.univ : Finset ι).powerset.erase ∅).filter (fun S ↦ S ≠ Finset.univ) := by
      ext S; simp [Finset.mem_erase, and_comm]
    rw [herase_eq,
      ← Finset.sum_filter_add_sum_filter_not
        (((Finset.univ : Finset ι).powerset.erase ∅).filter (fun S ↦ S ≠ Finset.univ))
        (fun S : Finset ι ↦ Odd (n - S.card))]
    have hodd_set : (((Finset.univ : Finset ι).powerset.erase ∅).filter
        (fun S ↦ S ≠ Finset.univ)).filter (fun S : Finset ι ↦ Odd (n - S.card)) =
        ((Finset.univ : Finset ι).powerset.erase ∅).filter
          (fun S ↦ S ≠ Finset.univ ∧ Odd (n - S.card)) := by ext S; simp [and_assoc]
    have heven_set : (((Finset.univ : Finset ι).powerset.erase ∅).filter
        (fun S ↦ S ≠ Finset.univ)).filter (fun S : Finset ι ↦ ¬ Odd (n - S.card)) =
        ((Finset.univ : Finset ι).powerset.erase ∅).filter
          (fun S ↦ S ≠ Finset.univ ∧ Even (n - S.card)) := by
      ext S; simp [and_assoc, Nat.not_odd_iff_even]
    rw [hodd_set, heven_set]
    have hodd_sum : (∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
        S ≠ Finset.univ ∧ Odd (n - S.card),
        (-1 : ℝ) ^ (n - S.card) * (p x * Real.log (marginalProb p S (S.restrict x)))) =
        -(p x * Real.log (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
          S ≠ Finset.univ ∧ Odd (n - S.card), marginalProb p S (S.restrict x))) := by
      rw [Real.log_prod fun S _ ↦ hmarg_ne S, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_filter.mp hS).2.2.neg_one_pow, neg_one_mul]
    have heven_sum : (∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
        S ≠ Finset.univ ∧ Even (n - S.card),
        (-1 : ℝ) ^ (n - S.card) * (p x * Real.log (marginalProb p S (S.restrict x)))) =
        p x * Real.log (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
          S ≠ Finset.univ ∧ Even (n - S.card), marginalProb p S (S.restrict x)) := by
      rw [Real.log_prod fun S _ ↦ hmarg_ne S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_filter.mp hS).2.2.neg_one_pow, one_mul]
    have hnum_ne : (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
        S ≠ Finset.univ ∧ Odd (n - S.card), marginalProb p S (S.restrict x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun S _ ↦ hmarg_ne S
    have hden_ne : (∏ S ∈ (Finset.univ : Finset ι).powerset.erase ∅ with
        S ≠ Finset.univ ∧ Even (n - S.card), marginalProb p S (S.restrict x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun S _ ↦ hmarg_ne S
    have hkirk_ne : kirkwoodApprox p x ≠ 0 := (kirkwoodApprox_pos_of_pos hp hp_pos).ne'
    rw [hodd_sum, heven_sum, Finset.card_univ, Nat.sub_self (Fintype.card ι), pow_zero, one_mul,
      marginalProb_univ, Real.log_div hkirk_ne hpx, kirkwoodApprox_def,
      Real.log_div hnum_ne hden_ne]
    ring

/-- Equivalent form `klDivBits p (kirkwoodApprox p) = -interactionInfoBits p`. -/
theorem klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    klDivBits p (kirkwoodApprox p) = -interactionInfoBits p := by
  rw [interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox hp, neg_neg]

/-- **Kullback–Leibler divergence identity for co-information against the Kirkwood superposition
approximation**: on a nonempty coordinate index set `ι` and for any pointwise nonnegative weight
function `p`, $I_n(p) = (-1)^n D(p \Vert \hat{p})$. -/
theorem mutualInfoBits_eq_neg_one_pow_mul_klDivBits_kirkwoodApprox [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    mutualInfoBits p = (-1 : ℝ) ^ (Fintype.card ι) * klDivBits p (kirkwoodApprox p) := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hinv : mutualInfoBits p = (-1 : ℝ) ^ (Fintype.card ι - 1) * interactionInfoBits p := by
    rw [interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]
  have hpow : (-1 : ℝ) ^ (Fintype.card ι) = -((-1 : ℝ) ^ (Fintype.card ι - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_neg_one]
  rw [hinv, interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox hp, hpow]; ring

/-- When the Kirkwood superposition approximation $\hat{p}$ is itself a probability distribution,
$J_n(p) = 0$ holds if and only if $p = \hat{p}$. -/
theorem interactionInfoBits_eq_zero_iff_eq_kirkwoodApprox_of_isProbDist [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hk : IsProbDist (kirkwoodApprox p)) :
    interactionInfoBits p = 0 ↔ p = kirkwoodApprox p := by
  have hsupp : ∀ x, p x ≠ 0 → kirkwoodApprox p x ≠ 0 := fun x hpx ↦
    (kirkwoodApprox_pos_of_pos hp.nonneg (lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx))).ne'
  rw [interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox hp.nonneg, neg_eq_zero,
    klDivBits_eq_zero_iff hp hk hsupp]

/-- Classical positivity of order-1 co-information (Shannon entropy in bits):
$0 \le I_1(X_i; p) = H_1(X_i; p)$ for any probability distribution `p`. -/
theorem subsetMutualInfoBits_singleton_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    (i : ι) : 0 ≤ subsetMutualInfoBits p {i} := by
  rw [subsetMutualInfoBits_singleton]
  exact subsetEntropyBits_nonneg hp {i}

/-- For distinct coordinates `i ≠ j`, pairwise mutual information coincides with pairwise total
correlation: $I_2(X_i; X_j; p) = G_2(\{i, j\}; p)$. -/
theorem subsetMutualInfoBits_pair_eq_subsetTotalCorrelationBits (p : (∀ i : ι, X i) → ℝ)
    {i j : ι} (hij : i ≠ j) :
    subsetMutualInfoBits p {i, j} = subsetTotalCorrelationBits p {i, j} := by
  rw [subsetMutualInfoBits_pair p hij, subsetTotalCorrelationBits_def, Finset.sum_pair hij]

/-- Classical positivity of pairwise mutual information: $0 \le I_2(X_i; X_j; p)$ for any
probability distribution `p` and distinct coordinates `i ≠ j`. -/
theorem subsetMutualInfoBits_pair_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    {i j : ι} (hij : i ≠ j) : 0 ≤ subsetMutualInfoBits p {i, j} := by
  rw [subsetMutualInfoBits_pair_eq_subsetTotalCorrelationBits p hij]
  exact subsetTotalCorrelationBits_nonneg hp {i, j}

/-- Classical positivity of order-1 interaction information: $0 \le J_1(X_i; p) = I_1(X_i; p)$
for any probability distribution `p`. -/
theorem subsetInteractionInfoBits_singleton_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    (i : ι) : 0 ≤ subsetInteractionInfoBits p {i} := by
  rw [subsetInteractionInfoBits_def, Finset.card_singleton, Nat.sub_self, pow_zero, one_mul]
  exact subsetMutualInfoBits_singleton_nonneg hp i

/-- Classical nonpositivity of pairwise interaction information: $J_2(X_i; X_j; p) = -I_2 \le 0$
for any probability distribution `p` and distinct coordinates `i ≠ j`. -/
theorem subsetInteractionInfoBits_pair_nonpos {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    {i j : ι} (hij : i ≠ j) : subsetInteractionInfoBits p {i, j} ≤ 0 := by
  rw [subsetInteractionInfoBits_def, Finset.card_pair hij,
    show (-1 : ℝ) ^ (2 - 1) = -1 by norm_num, neg_one_mul]
  exact neg_nonpos.mpr (subsetMutualInfoBits_pair_nonneg hp hij)

end KirkwoodAndInteractionInformation

end Papers.arxiv_2103_02002
