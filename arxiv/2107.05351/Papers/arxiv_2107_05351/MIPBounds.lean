module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee,
   "Optimality-Based Clustering: An Inverse Optimization Approach", arXiv:2107.05351 (v3),
   https://arxiv.org/abs/2107.05351, DOI: https://doi.org/10.1016/j.orl.2021.12.012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05351.MIPFormulations

/-!
# Mixed-Integer Programming Bounds and Exactness for Stability-Driven Clustering

This module establishes the core lower-bound, upper-bound, compactness-based attainment,
dimension-three automatic linear-independence threshold, and exactness theorems for the
mixed-integer linear/convex formulations `SC-LB` and `SC-UB` from Shahmoradi and Lee,
*Optimality-Based Clustering: An Inverse Optimization Approach*.

## Main declarations

All declarations live in `Papers.arxiv_2107_05351.OptimalityClustering`:
- `proposition_strict_MIP_lb`: under finite well-posedness, `1 ≤ p`, and sufficient big-$M$
  constants `(M₁, M₂, M₃)`, there exists an `SC-LB`-feasible point with objective at most
  `scOptVal P p`; hence `mipLBOptVal P p M₁ M₂ M₃ ≤ scOptVal P p`.
- `IsOptimalMIPLB.mipObj_le_scOptVal`, `exists_isOptimalMIPLB`: every optimal `SC-LB` solution
  attains at most `scOptVal P p`, and optimal `SC-LB` solutions exist by compactness of the finite
  union of slices.
- `scOptVal_le_mipObj_of_strictConic_linearIndep`, `proposition_strict_MIP_eq`: repaired exactness
  conditions for `SC-LB` under per-$k$ strict conic membership and per-$k$ linear independence of
  the selected active rows.
- `linearIndependent_of_irredundant_active_card_le_three`,
  `linearIndependent_selected_of_isMIPLBFeasible_of_card_le_three`,
  `proposition_strict_MIP_eq_of_card_le_three`,
  `proposition_strict_MIP_ub_literal_of_card_le_three`: automatic per-$k$ active-row linear
  independence under irredundancy in dimension `n ≤ 3`, yielding exactness for `SC-LB` under
  per-$k$ strict conic membership and validity of literal `SC-UB` without explicit
  linear-independence constraints when `Fintype.card n ≤ 3`.
- `exists_isOptimalMIPUB`: compactness-based attainment for `SC-UB` whenever `IsMIPUBFeasible` is
  nonempty.
- `proposition_strict_MIP_ub`: for `0 < α`, every `IsMIPUBFeasible` point yields
  `scOptVal P p ≤ mipObj P p x`, hence `scOptVal P p ≤ mipUBOptVal P p M₁ M₂ M₃ α`.
- `exists_pos_alpha_mipUB_exact_of_same_constraints`: when all decision makers share a common
  well-posed decision problem `dm₀`, there exists `α > 0` for which `SC-UB` is feasible and exact
  (`mipUBOptVal P p M₁ M₂ M₃ α = scOptVal P p`).

## Source correspondence

Corresponds to Shahmoradi & Lee (`arXiv:2107.05351v3`):
- Proposition 4(i): `proposition_strict_MIP_lb`, `IsOptimalMIPLB.mipObj_le_scOptVal`,
  `exists_isOptimalMIPLB`.
- Proposition 4(ii): `scOptVal_le_mipObj_of_strictConic_linearIndep`,
  `proposition_strict_MIP_eq`, `proposition_strict_MIP_eq_of_card_le_three`.
- Proposition 5: `exists_isOptimalMIPUB`, `proposition_strict_MIP_ub`,
  `proposition_strict_MIP_ub_literal_of_card_le_three`,
  `exists_pos_alpha_mipUB_exact_of_same_constraints`.

## Formalization Notes

In the source paper:
1. Proposition 4(ii) asserts exactness from the pooled strict conic hull
   condition across all decision makers in cluster `ℓ` (`IsPooledStrictConic`), omitting both
   per-$k$ strict conic membership for every $k$ assigned to `ℓ` and per-$k$ linear independence of
   the active rows selected by `v^k`.
2. Formulation Eq. (8) and Proposition 5
   omit per-$k$ linear independence of the selected active rows; in dimensions `n ≤ 3`
   irredundancy makes active sets of size `≤ n` linearly independent automatically, whereas for
   `n ≥ 4` linearly dependent active rows can admit strictly positive multipliers without uniquely
   isolating an extreme point.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2107_05351

namespace OptimalityClustering

/-! ### Private continuity, indicator-filter, KKT-to-MIP, and compactness helpers -/

section Helpers

private lemma continuous_sum_univ {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from by
      ext a; exact Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_mulVec_apply {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    Continuous fun x : n → ℝ ↦ (A *ᵥ x) i := by
  simpa [Matrix.mulVec, dotProduct] using continuous_sum_univ Finset.univ
    (fun j (x : n → ℝ) ↦ A i j * x j) fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma continuous_transpose_mulVec_apply {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (j : n) : Continuous fun y : m → ℝ ↦ (Aᵀ *ᵥ y) j := by
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using continuous_sum_univ Finset.univ
    (fun i (y : m → ℝ) ↦ A i j * y i) fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma sum_boolToReal_eq_card_filter {ι : Type*} [Fintype ι] (p : ι → Bool) :
    ∑ i : ι, boolToReal (p i) = ((Finset.univ.filter fun i ↦ p i = true).card : ℝ) := by
  classical
  calc ∑ i : ι, boolToReal (p i) = ∑ i : ι, (if p i = true then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by cases p i <;> simp
    _ = ((Finset.univ.filter fun i ↦ p i = true).card : ℝ) := by simp [Finset.sum_boole]

private lemma card_filter_eq_of_sum_boolToReal_eq {ι : Type*} [Fintype ι] (p : ι → Bool)
    {k : ℕ} (h : ∑ i : ι, boolToReal (p i) = (k : ℝ)) :
    (Finset.univ.filter fun i ↦ p i = true).card = k := by
  rw [sum_boolToReal_eq_card_filter] at h; exact Nat.cast_injective h

private def filterEquivSubtypeTrue {ι : Type*} [Fintype ι] (p : ι → Bool) :
    (Finset.univ.filter fun i ↦ p i = true) ≃ {i : ι // p i = true} :=
  { toFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
    invFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma linearIndependent_subtype_congr {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : ι → Prop} (hpq : ∀ i, p i ↔ q i) (g : ι → E) :
    LinearIndependent ℝ (fun i : {i // p i} ↦ g i.1) ↔
      LinearIndependent ℝ (fun i : {i // q i} ↦ g i.1) :=
  let e := Equiv.subtypeEquivRight hpq
  ⟨fun h ↦ h.comp e.symm e.symm.injective, fun h ↦ h.comp e e.injective⟩

private lemma linearIndependent_filter_iff {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (p : ι → Bool) (g : ι → E) :
    LinearIndependent ℝ (fun i : {i // p i = true} ↦ g i.1) ↔
      LinearIndependent ℝ (fun i : (Finset.univ.filter fun i ↦ p i = true) ↦ g i.1) := by
  classical
  let e := filterEquivSubtypeTrue p
  exact ⟨fun h ↦ h.comp e e.injective, fun h ↦ h.comp e.symm e.symm.injective⟩

private lemma strictConicHull_filter_iff {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] [Module ℝ E] (p : ι → Bool) (g : ι → E) (c : E) :
    c ∈ LinearProgramming.strictConicHull ℝ (fun i : {i // p i = true} ↦ g i.1) ↔
      c ∈ LinearProgramming.strictConicHull ℝ
        (fun i : (Finset.univ.filter fun i ↦ p i = true) ↦ g i.1) := by
  classical
  let e := filterEquivSubtypeTrue p
  simp only [LinearProgramming.mem_strictConicHull_iff]
  refine ⟨fun ⟨w, hw, hsum⟩ ↦ ⟨fun i ↦ w (e i), fun i ↦ hw (e i), ?_⟩,
    fun ⟨w, hw, hsum⟩ ↦ ⟨fun i ↦ w (e.symm i), fun i ↦ hw (e.symm i), ?_⟩⟩
  · rw [← hsum]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · rw [← hsum]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma isClosed_setOf_const {α : Type*} [TopologicalSpace α] (P : Prop) :
    IsClosed { _x : α | P } := by
  by_cases h : P
  · rw [show { _x : α | P } = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ h]
    exact isClosed_univ
  · rw [show { _x : α | P } = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ h]
    exact isClosed_empty

private lemma isClosed_forall_pred {α ι : Type*} [TopologicalSpace α] (P : ι → α → Prop)
    (hP : ∀ i, IsClosed {a : α | P i a}) : IsClosed {a : α | ∀ i, P i a} := by
  rw [show {a : α | ∀ i, P i a} = ⋂ i, {a : α | P i a} from by ext a; simp]
  exact isClosed_iInter hP

private lemma isMIPLBFeasible_of_kkt_active_basis {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {G : L → Finset K} {c : L → (n → ℝ)} {x : K → (n → ℝ)} {y : (k : K) → (m k → ℝ)}
    (hfeasSC : IsSCFeasible G c) (hkkt : IsSCKKTFeasible P G c x y)
    {I : ∀ k : K, Finset (m k)} (hI_card : ∀ k, (I k).card = Fintype.card n)
    (hI_li : ∀ k, LinearIndependent ℝ (fun i : I k ↦ (P.dm k).constraints i.1))
    (hI_act : ∀ k, ∀ i ∈ I k, ((P.dm k).constraints *ᵥ x k) i = (P.dm k).rhs i)
    (hI_out : ∀ k, ∀ i ∉ I k, y k i = 0)
    (u : K → L → Bool) (v : (k : K) → m k → Bool)
    (hu : ∀ k ℓ, u k ℓ = true ↔ assignOfPartition hfeasSC.isClusterPartition k = ℓ)
    (hv : ∀ k i, v k i = true ↔ i ∈ I k)
    {cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hDecomp : ∀ ℓ, IsL1Decomp (c ℓ) (cPos ℓ) (cNeg ℓ) (z ℓ)) :
    IsMIPLBFeasible P M₁ M₂ M₃ u v x y c cPos cNeg z := by
  classical
  have hpart := hfeasSC.isClusterPartition
  have hu_sum : ∀ k : K, ∑ ℓ : L, boolToReal (u k ℓ) = 1 := fun k ↦
    (sum_boolToReal_eq_one_iff (u k)).mpr
      ⟨assignOfPartition hpart k, (hu k _).mpr rfl, fun ℓ hℓ ↦ ((hu k ℓ).mp hℓ).symm⟩
  have hv_sum : ∀ k : K, ∑ i : m k, boolToReal (v k i) = (Fintype.card n : ℝ) := fun k ↦ by
    rw [sum_boolToReal_eq_card_filter,
      show (Finset.univ.filter fun i ↦ v k i = true) = I k from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv k i], hI_card k]
  have h_kkt := (isSCKKTFeasible_iff.mp hkkt).2
  rw [isMIPLBFeasible_iff]
  refine ⟨fun ℓ k j ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_, hv_sum, hu_sum, hDecomp, fun k i ↦ ?_⟩
  · have hdual := (h_kkt _ k (assignOfPartition_spec hpart k)).2.isDualFeasible.transpose_mulVec_eq
    by_cases huk : u k ℓ = true
    · have heq : ((P.dm k).constraintsᵀ *ᵥ y k) j = c ℓ j := by rw [hdual, (hu k ℓ).mp huk]
      rw [huk, boolToReal_true, sub_self, mul_zero, sub_zero, add_zero, heq]; exact ⟨le_rfl, le_rfl⟩
    · rw [Bool.eq_false_iff.mpr huk, boolToReal_false, sub_zero, mul_one]
      have hdiff := hM.abs_sub_le (hfeasSC.mem_unitSphereL1 (assignOfPartition hpart k))
        (hfeasSC.mem_unitSphereL1 ℓ) j
      rw [abs_le] at hdiff
      simpa [hdual] using (⟨by linarith, by linarith⟩ :
        c (assignOfPartition hpart k) j - M₁ ≤ c ℓ j ∧
        c ℓ j ≤ c (assignOfPartition hpart k) j + M₁)
  · by_cases hi : i ∈ I k
    · rw [(hv k i).mpr hi, boolToReal_true, mul_one]
      have hdf := (h_kkt _ k (assignOfPartition_spec hpart k)).2.isDualFeasible
      exact hM.dual_le (hI_li k) (hfeasSC.mem_unitSphereL1 _) hdf.nonneg (hI_out k)
        hdf.transpose_mulVec_eq i
    · rw [Bool.eq_false_iff.mpr fun h ↦ hi ((hv k i).mp h), boolToReal_false, mul_zero,
        hI_out k i hi]
  · have hpf := (DecisionProblem.mem_optSet_iff.mp
      (h_kkt _ k (assignOfPartition_spec hpart k)).1).isFeasible
    refine ⟨hpf.le_mulVec i, ?_⟩
    by_cases hi : i ∈ I k
    · rw [(hv k i).mpr hi, boolToReal_true, sub_self, mul_zero, add_zero]; exact (hI_act k i hi).le
    · rw [Bool.eq_false_iff.mpr fun h ↦ hi ((hv k i).mp h), boolToReal_false, sub_zero, mul_one]
      have hslack := hM.slack_le (DecisionProblem.mem_feasibleSet_iff.mpr hpf) i; linarith
  · exact (h_kkt _ k (assignOfPartition_spec hpart k)).2.isDualFeasible.nonneg i

private lemma exists_min_of_finite_compact_slices {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : ℝ} (Extra : (K → L → Bool) → ((k : K) → m k → Bool) →
      (L → n → Bool) → ((k : K) → m k → ℝ) → Prop)
    (hExtra_closed : ∀ u v z, IsClosed {lam | Extra u v z lam})
    (hne : ∃ u v x lam c cPos cNeg z,
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧ Extra u v z lam) :
    ∃ u v x lam c cPos cNeg z,
      (IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧ Extra u v z lam) ∧
      (∀ u' v' x' lam' c' cPos' cNeg' z',
        IsMIPLBFeasible P M₁ M₂ M₃ u' v' x' lam' c' cPos' cNeg' z' ∧ Extra u' v' z' lam' →
          mipObj P p x ≤ mipObj P p x') := by
  classical
  let E := (K → (n → ℝ)) × ((k : K) → (m k → ℝ)) ×
    (L → (n → ℝ)) × (L → (n → ℝ)) × (L → (n → ℝ))
  let D := (K → L → Bool) × ((k : K) → m k → Bool) × (L → n → Bool)
  let Box : Set E :=
    (Set.univ.pi fun k ↦ (P.dm k).feasibleSet) ×ˢ
    (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (max 0 M₂)) ×ˢ
    (Set.univ.pi fun _ ↦ unitSphereL1 n) ×ˢ
    (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hBox_compact : IsCompact Box :=
    IsCompact.prod
      (isCompact_univ_pi fun k ↦ (hP.dm_isWellPosed k).isCompactPolyhedron.isCompact)
      (IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
      (IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_unitSphereL1 n)
      (IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc))))
  let Slice : D → Set E := fun d ↦
    {e | IsMIPLBFeasible P M₁ M₂ M₃ d.1 d.2.1 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 d.2.2 ∧
      Extra d.1 d.2.1 d.2.2 e.2.1}
  have hSlice_sub : ∀ d : D, Slice d ⊆ Box := fun d e ⟨hfeas, _⟩ ↦
    ⟨fun k _ ↦ hfeas.isPrimalFeasible k,
      ⟨fun k _ i _ ↦ ⟨hfeas.lam_nonneg k i,
        (hfeas.lam_le_mul_boolToReal k i).trans (by cases d.2.1 k i <;> simp)⟩,
      ⟨fun ℓ _ ↦ hfeas.mem_unitSphereL1 ℓ,
      ⟨fun ℓ _ j _ ↦ ⟨(hfeas.isL1Decomp ℓ).2.2.2.2.1 j,
        ((hfeas.isL1Decomp ℓ).2.1 j).trans (boolToReal_le_one _)⟩,
      fun ℓ _ j _ ↦ ⟨(hfeas.isL1Decomp ℓ).2.2.2.2.2 j, by
        have := (hfeas.isL1Decomp ℓ).2.2.1 j; have := boolToReal_nonneg (d.2.2 ℓ j); linarith⟩⟩⟩⟩⟩
  have hSlice_closed : ∀ d : D, IsClosed (Slice d) := fun d ↦ by
    have hclam : Continuous (fun e : E ↦ e.2.1) := continuous_fst.comp continuous_snd
    have hcxk (k : K) : Continuous fun e : E ↦ e.1 k := (continuous_apply k).comp continuous_fst
    have hclamk (k : K) : Continuous fun e : E ↦ e.2.1 k := (continuous_apply k).comp hclam
    have hcc (ℓ : L) (j : n) : Continuous fun e : E ↦ e.2.2.1 ℓ j := (continuous_apply j).comp
      ((continuous_apply ℓ).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have hccp (ℓ : L) (j : n) : Continuous fun e : E ↦ e.2.2.2.1 ℓ j :=
      (continuous_apply j).comp ((continuous_apply ℓ).comp
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    have hccn (ℓ : L) (j : n) : Continuous fun e : E ↦ e.2.2.2.2 ℓ j :=
      (continuous_apply j).comp ((continuous_apply ℓ).comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    have h7b : IsClosed {e : E | ∀ ℓ k j,
        ((P.dm k).constraintsᵀ *ᵥ e.2.1 k) j - M₁ * (1 - boolToReal (d.1 k ℓ)) ≤ e.2.2.1 ℓ j ∧
        e.2.2.1 ℓ j ≤
          ((P.dm k).constraintsᵀ *ᵥ e.2.1 k) j + M₁ * (1 - boolToReal (d.1 k ℓ))} :=
      isClosed_forall_pred _ fun ℓ ↦ isClosed_forall_pred _ fun k ↦ isClosed_forall_pred _ fun j ↦
        let hm := (continuous_transpose_mulVec_apply (P.dm k).constraints j).comp (hclamk k)
        (isClosed_le (hm.sub continuous_const) (hcc ℓ j)).inter
          (isClosed_le (hcc ℓ j) (hm.add continuous_const))
    have h7c : IsClosed {e : E | ∀ k i, e.2.1 k i ≤ M₂ * boolToReal (d.2.1 k i)} :=
      isClosed_forall_pred _ fun k ↦ isClosed_forall_pred _ fun i ↦
        isClosed_le ((continuous_apply i).comp (hclamk k)) continuous_const
    have h7d : IsClosed {e : E | ∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ e.1 k) i ∧
        ((P.dm k).constraints *ᵥ e.1 k) i ≤
          (P.dm k).rhs i + M₃ * (1 - boolToReal (d.2.1 k i))} :=
      isClosed_forall_pred _ fun k ↦ isClosed_forall_pred _ fun i ↦
        let hm := (continuous_mulVec_apply (P.dm k).constraints i).comp (hcxk k)
        (isClosed_le continuous_const hm).inter (isClosed_le hm continuous_const)
    have h7g : IsClosed {e : E | ∀ ℓ,
        IsL1Decomp (e.2.2.1 ℓ) (e.2.2.2.1 ℓ) (e.2.2.2.2 ℓ) (d.2.2 ℓ)} :=
      isClosed_forall_pred _ fun ℓ ↦ by
        rw [show {e : E | IsL1Decomp (e.2.2.1 ℓ) (e.2.2.2.1 ℓ) (e.2.2.2.2 ℓ) (d.2.2 ℓ)} =
            {e : E | ∀ j, e.2.2.1 ℓ j = e.2.2.2.1 ℓ j - e.2.2.2.2 ℓ j} ∩
            {e : E | ∀ j, e.2.2.2.1 ℓ j ≤ boolToReal (d.2.2 ℓ j)} ∩
            {e : E | ∀ j, e.2.2.2.2 ℓ j ≤ 1 - boolToReal (d.2.2 ℓ j)} ∩
            {e : E | ∑ j, (e.2.2.2.1 ℓ j + e.2.2.2.2 ℓ j) = 1} ∩
            {e : E | ∀ j, 0 ≤ e.2.2.2.1 ℓ j} ∩ {e : E | ∀ j, 0 ≤ e.2.2.2.2 ℓ j} from by
          ext e; simp only [isL1Decomp_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff,
            Pi.sub_apply]; tauto]
        refine (((((isClosed_forall_pred _ fun j ↦ isClosed_eq (hcc ℓ j)
          ((hccp ℓ j).sub (hccn ℓ j))).inter
          (isClosed_forall_pred _ fun j ↦ isClosed_le (hccp ℓ j) continuous_const)).inter
          (isClosed_forall_pred _ fun j ↦ isClosed_le (hccn ℓ j) continuous_const)).inter
          (isClosed_eq (continuous_sum_univ Finset.univ
            (fun j e ↦ e.2.2.2.1 ℓ j + e.2.2.2.2 ℓ j)
            fun j _ ↦ (hccp ℓ j).add (hccn ℓ j)) continuous_const)).inter
          (isClosed_forall_pred _ fun j ↦ isClosed_le continuous_const (hccp ℓ j))).inter
          (isClosed_forall_pred _ fun j ↦ isClosed_le continuous_const (hccn ℓ j))
    have h7l : IsClosed {e : E | ∀ k i, 0 ≤ e.2.1 k i} := isClosed_forall_pred _ fun k ↦
      isClosed_forall_pred _ fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp
        (hclamk k))
    rw [show Slice d =
        {e : E | ∀ ℓ k j,
          ((P.dm k).constraintsᵀ *ᵥ e.2.1 k) j - M₁ * (1 - boolToReal (d.1 k ℓ)) ≤ e.2.2.1 ℓ j ∧
          e.2.2.1 ℓ j ≤
            ((P.dm k).constraintsᵀ *ᵥ e.2.1 k) j + M₁ * (1 - boolToReal (d.1 k ℓ))} ∩
        {e : E | ∀ k i, e.2.1 k i ≤ M₂ * boolToReal (d.2.1 k i)} ∩
        {e : E | ∀ k i, (P.dm k).rhs i ≤ ((P.dm k).constraints *ᵥ e.1 k) i ∧
          ((P.dm k).constraints *ᵥ e.1 k) i ≤
            (P.dm k).rhs i + M₃ * (1 - boolToReal (d.2.1 k i))} ∩
        {e : E | ∀ k, ∑ i : m k, boolToReal (d.2.1 k i) = (Fintype.card n : ℝ)} ∩
        {e : E | ∀ k, ∑ ℓ : L, boolToReal (d.1 k ℓ) = 1} ∩
        {e : E | ∀ ℓ, IsL1Decomp (e.2.2.1 ℓ) (e.2.2.2.1 ℓ) (e.2.2.2.2 ℓ) (d.2.2 ℓ)} ∩
        {e : E | ∀ k i, 0 ≤ e.2.1 k i} ∩ {e : E | Extra d.1 d.2.1 d.2.2 e.2.1} from by
      ext e; simp only [Slice, isMIPLBFeasible_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]
    exact (((((((h7b.inter h7c).inter h7d).inter (isClosed_setOf_const _)).inter
      (isClosed_setOf_const _)).inter h7g).inter h7l).inter
      ((hExtra_closed d.1 d.2.1 d.2.2).preimage hclam))
  let S : Set ℝ := ⋃ d : D, (fun e : E ↦ mipObj P p e.1) '' (Slice d)
  have hS_compact : IsCompact S := isCompact_iUnion fun d ↦
    (hBox_compact.of_isClosed_subset (hSlice_closed d) (hSlice_sub d)).image
      ((continuous_mipObj P p).comp continuous_fst)
  have hS_ne : S.Nonempty :=
    let ⟨u, v, x, lam, c, cPos, cNeg, z, hfeas, hextra⟩ := hne
    ⟨mipObj P p x, Set.mem_iUnion.mpr
      ⟨⟨u, v, z⟩, ⟨⟨x, lam, c, cPos, cNeg⟩, ⟨hfeas, hextra⟩, rfl⟩⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  obtain ⟨d, e, he, hr₀_eq⟩ := Set.mem_iUnion.mp hr₀_mem
  refine ⟨d.1, d.2.1, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, d.2.2, he,
    fun u' v' x' lam' c' cPos' cNeg' z' h' ↦ ?_⟩
  dsimp only at hr₀_eq; rw [hr₀_eq]
  exact hr₀_min (Set.mem_iUnion.mpr ⟨⟨u', v', z'⟩, ⟨⟨x', lam', c', cPos', cNeg'⟩, h', rfl⟩⟩)

end Helpers

/-! ### Lower-bound validity, attainment, and repaired exactness for `SC-LB` -/

section MIPLowerBound

/-- Lower-bound proposition (Proposition 4(i)): for any finite well-posed clustering
problem, `1 ≤ p`, and sufficient big-$M$ constants `(M₁, M₂, M₃)`, there exists an `SC-LB`-feasible
point whose objective is at most `scOptVal P p`; hence `mipLBOptVal P p M₁ M₂ M₃ ≤ scOptVal P p`. -/
theorem proposition_strict_MIP_lb {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃) :
    (∃ u v x lam c cPos cNeg z,
      IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z ∧ mipObj P p x ≤ scOptVal P p) ∧
    mipLBOptVal P p M₁ M₂ M₃ ≤ scOptVal P p := by
  classical
  obtain ⟨G, c, x, y, hopt, hkkt, hobj_eq, hworst_eq, _, hbasis⟩ := theorem_corner_point hP p
  have hfeasSC := hopt.isSCFeasible; have hpart := hfeasSC.isClusterPartition
  have hI_ex : ∀ k : K, ∃ I : Finset (m k), I.card = Fintype.card n ∧
      LinearIndependent ℝ (fun i : I ↦ (P.dm k).constraints i.1) ∧
      (∀ i ∈ I, ((P.dm k).constraints *ᵥ x k) i = (P.dm k).rhs i) ∧
      (∀ i ∉ I, y k i = 0) := fun k ↦ by
    obtain ⟨I, hc, hli, hact, hout, _⟩ := hbasis _ k (assignOfPartition_spec hpart k)
    exact ⟨I, hc, hli, hact, hout⟩
  choose I hI_card hI_li hI_act hI_out using hI_ex
  choose cPos cNeg z hDecomp using
    fun ℓ : L ↦ exists_isL1Decomp_of_mem_unitSphereL1 (hfeasSC.mem_unitSphereL1 ℓ)
  let u : K → L → Bool := fun k ℓ ↦ decide (assignOfPartition hpart k = ℓ)
  let v : (k : K) → m k → Bool := fun k i ↦ decide (i ∈ I k)
  have hfeasLB := isMIPLBFeasible_of_kkt_active_basis hM hfeasSC hkkt hI_card hI_li hI_act hI_out
    u v (fun k ℓ ↦ by simp [u]) (fun k i ↦ by simp [v]) hDecomp
  have hmip_eq : mipObj P p x = scOptVal P p := by
    rw [← scKKTObj_eq_mipObj p P hpart x, hobj_eq, hworst_eq]
  have hle_opt : mipLBOptVal P p M₁ M₂ M₃ ≤ scOptVal P p := by
    rw [mipLBOptVal_def, ← hmip_eq]
    refine csInf_le ⟨0, ?_⟩ ⟨u, v, x, y, c, cPos, cNeg, z, hfeasLB, rfl⟩
    rintro _ ⟨_, _, x', _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p x'
  exact ⟨⟨u, v, x, y, c, cPos, cNeg, z, hfeasLB, hmip_eq.le⟩, hle_opt⟩

/-- Objective bound for any optimal `SC-LB` solution under sufficient big-$M$ parameters. -/
theorem IsOptimalMIPLB.mipObj_le_scOptVal {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
    {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hopt : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z) :
    mipObj P p x ≤ scOptVal P p := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, hfeas', hle'⟩, _⟩ := proposition_strict_MIP_lb hP p hM
  exact (hopt.le_mipObj hfeas').trans hle'

/-- Existence of an optimal solution to `SC-LB` for finite well-posed problems, `1 ≤ p`, and
sufficient big-$M$ parameters. -/
theorem exists_isOptimalMIPLB {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃) :
    ∃ u v x lam c cPos cNeg z, IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z := by
  obtain ⟨⟨u₀, v₀, x₀, lam₀, c₀, cPos₀, cNeg₀, z₀, hfeas₀, _⟩, _⟩ :=
    proposition_strict_MIP_lb hP p hM
  obtain ⟨u, v, x, lam, c, cPos, cNeg, z, ⟨hfeas, _⟩, hmin⟩ :=
    exists_min_of_finite_compact_slices hP p (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
      (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ isClosed_univ)
      ⟨u₀, v₀, x₀, lam₀, c₀, cPos₀, cNeg₀, z₀, hfeas₀, trivial⟩
  exact ⟨u, v, x, lam, c, cPos, cNeg, z, hfeas,
    fun u' v' x' lam' c' cPos' cNeg' z' h' ↦ hmin u' v' x' lam' c' cPos' cNeg' z' ⟨h', trivial⟩⟩

/-- For any `SC-LB`-feasible point whose cluster cost vectors lie in the per-`k` strict conic hull
of linearly independent selected active rows, `scOptVal P p ≤ scObj P p G c ≤ mipObj P p x` holds
for every `p : ℝ≥0∞` without well-posedness or big-$M$ sufficiency hypotheses. -/
theorem scOptVal_le_mipObj_of_strictConic_linearIndep
    {K L : Type*} {m : K → Type*} {n : Type*} [Fintype K] [Fintype L] [∀ k, Fintype (m k)]
    [Fintype n] {P : ClusteringProblem K L m n} (p : ℝ≥0∞) {M₁ M₂ M₃ : ℝ}
    {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
    {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hfeas : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z)
    (hcone : ∀ ℓ k, u k ℓ = true → c ℓ ∈ LinearProgramming.strictConicHull ℝ
      (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1))
    (hli : ∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)) :
    scOptVal P p ≤ scObj P p (Finset.univ.filter fun k ↦ u k · = true) c ∧
    scObj P p (Finset.univ.filter fun k ↦ u k · = true) c ≤ mipObj P p x := by
  classical
  let G : L → Finset K := fun ℓ ↦ Finset.univ.filter fun k ↦ u k ℓ = true
  have hfeasSC : IsSCFeasible G c :=
    isSCFeasible_iff.mpr ⟨hfeas.isClusterPartition_assign, hfeas.mem_unitSphereL1⟩
  have hlb : scOptVal P p ≤ scObj P p G c := by
    rw [scOptVal_def]; refine csInf_le ⟨0, ?_⟩ ⟨G, c, hfeasSC, rfl⟩
    rintro _ ⟨G', c', _, rfl⟩; exact scObj_nonneg P p G' c'
  have hub : scObj P p G c ≤ mipObj P p x := by
    rw [scObj_def]; refine Real.sSup_le ?_ (mipObj_nonneg P p x)
    rintro _ ⟨ℓ, rfl⟩; dsimp only; rw [clusterInstability_def]
    refine Real.sSup_le ?_ (mipObj_nonneg P p x)
    rintro _ ⟨k, hk, rfl⟩; dsimp only
    have hpf : LinearProgramming.IsFreeIneqPrimalFeasible
        (P.dm k).constraints (P.dm k).rhs (x k) := by
      rw [← DecisionProblem.isFeasible_def]; exact hfeas.isPrimalFeasible k
    have hopt_set : (P.dm k).optSet (c ℓ) = {x k} := by
      rw [DecisionProblem.optSet_def]
      exact LinearProgramming.freeIneqOptSet_eq_singleton_of_strictConicHull_basis hpf
        (fun i hi ↦ hfeas.active_eq (Finset.mem_filter.mp hi).2)
        (card_filter_eq_of_sum_boolToReal_eq (v k) (hfeas.sum_v_eq_card k))
        ((linearIndependent_filter_iff (v k) (P.dm k).constraints).mp (hli k))
        ((strictConicHull_filter_iff (v k) (P.dm k).constraints (c ℓ)).mp
          (hcone ℓ k (Finset.mem_filter.mp hk).2))
    rw [pointInstability_def, hopt_set, Set.image_singleton, csSup_singleton]
    exact le_mipObj_of_mem P p x k
  exact ⟨hlb, hub⟩

/-- Repaired exactness theorem (Proposition 4(ii)): an optimal `SC-LB` solution
satisfying per-$k$ strict conic membership and per-$k$ linear independence of the selected active
rows attains `scOptVal P p` and induces an optimal `SC(K, L)` solution. -/
theorem proposition_strict_MIP_eq {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [Fintype L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
    {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hopt : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z)
    (hcone : ∀ ℓ k, u k ℓ = true → c ℓ ∈ LinearProgramming.strictConicHull ℝ
      (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1))
    (hli : ∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)) :
    mipObj P p x = scOptVal P p ∧ mipLBOptVal P p M₁ M₂ M₃ = scOptVal P p ∧
    IsOptimalSC P p (Finset.univ.filter fun k ↦ u k · = true) c := by
  classical
  let G : L → Finset K := fun ℓ ↦ Finset.univ.filter fun k ↦ u k ℓ = true
  obtain ⟨hlb_sc, hsc_mip⟩ := scOptVal_le_mipObj_of_strictConic_linearIndep p hopt.1 hcone hli
  have hmip_le : mipObj P p x ≤ scOptVal P p := hopt.mipObj_le_scOptVal hP hM
  have hmip_eq : mipObj P p x = scOptVal P p := le_antisymm hmip_le (hlb_sc.trans hsc_mip)
  have hval_eq := ((isOptimalMIPLB_iff_eq_mipLBOptVal.mp hopt).2).symm.trans hmip_eq
  have hfeasSC : IsSCFeasible G c :=
    isSCFeasible_iff.mpr ⟨hopt.1.isClusterPartition_assign, hopt.1.mem_unitSphereL1⟩
  exact ⟨hmip_eq, hval_eq,
    isOptimalSC_iff_scObj_eq_scOptVal.mpr ⟨hfeasSC, le_antisymm (hsc_mip.trans hmip_le) hlb_sc⟩⟩

end MIPLowerBound

/-! ### Dimension `n ≤ 3` automatic linear independence threshold -/

section DimensionThreeThreshold

private lemma neg_filter_nonempty_of_sum_smul_eq_zero {m n : Type*} [Fintype n]
    {a : m → n → ℝ} {b : m → ℝ} {I : Finset m} {x x₀ : n → ℝ}
    (hxact : ∀ i ∈ I, a i ⬝ᵥ x = b i) (hx₀ : ∀ i, a i ⬝ᵥ x₀ < b i)
    {g : I → ℝ} (hgsum : ∑ i : I, g i • a i.1 = 0) {i₀ : I} (hi₀ : g i₀ ≠ 0) :
    (Finset.univ.filter fun i : I ↦ g i < 0).Nonempty := by
  classical
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty] at hnone
  have hgnn : ∀ i : I, 0 ≤ g i := fun i ↦ by
    by_contra hlt; push Not at hlt
    exact Finset.notMem_empty i (hnone ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  have hpos_diff : ∀ i : I, 0 < a i.1 ⬝ᵥ (x - x₀) := fun i ↦ by
    rw [dotProduct_sub, hxact i.1 i.2]; linarith [hx₀ i.1]
  have hsum_zero : ∑ i : I, g i * (a i.1 ⬝ᵥ (x - x₀)) = 0 := by
    have heq : ∑ i : I, g i * (a i.1 ⬝ᵥ (x - x₀)) =
        (∑ i : I, g i • a i.1) ⬝ᵥ (x - x₀) := by
      simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [heq, hgsum, zero_dotProduct]
  have hterm_pos : 0 < g i₀ * (a i₀.1 ⬝ᵥ (x - x₀)) :=
    mul_pos (lt_of_le_of_ne (hgnn i₀) hi₀.symm) (hpos_diff i₀)
  have hsum_pos : 0 < ∑ i : I, g i * (a i.1 ⬝ᵥ (x - x₀)) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hgnn i) (hpos_diff i).le)
      ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  linarith

private lemma linearIndependent_of_irredundant_active_card_le_three_aux {m n : Type*} [Fintype n]
    {a : m → n → ℝ} {b : m → ℝ}
    (hirr : Optimization.LatticeFree.IsIrredundantHalfspaceRep a b)
    {I : Finset m} (hcard : I.card ≤ 3) {x : n → ℝ} (hxact : ∀ i ∈ I, a i ⬝ᵥ x = b i) :
    LinearIndependent ℝ (fun i : I ↦ a i.1) := by
  classical
  by_contra hnot
  obtain ⟨g, hgsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  obtain ⟨x₀, hx₀⟩ := hirr.2.1
  have hneg_g : (Finset.univ.filter fun i : I ↦ g i < 0).Nonempty :=
    neg_filter_nonempty_of_sum_smul_eq_zero hxact hx₀ hgsum hi₀
  have hneg_ng : (Finset.univ.filter fun i : I ↦ (-g) i < 0).Nonempty := by
    refine neg_filter_nonempty_of_sum_smul_eq_zero hxact hx₀ ?_ (neg_ne_zero.mpr hi₀)
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero]
  let Sneg : Finset I := Finset.univ.filter fun i : I ↦ g i < 0
  let Spos : Finset I := Finset.univ.filter fun i : I ↦ 0 < g i
  have hSpos_eq : Spos = Finset.univ.filter fun i : I ↦ (-g) i < 0 := by
    ext i; simp [Spos]
  have hSneg_ne : Sneg.Nonempty := hneg_g
  have hSpos_ne : Spos.Nonempty := hSpos_eq ▸ hneg_ng
  have hdisj : Disjoint Sneg Spos := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hsum_card : Sneg.card + Spos.card ≤ I.card := by
    calc Sneg.card + Spos.card = (Sneg ∪ Spos).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset I).card := Finset.card_le_univ _
      _ = I.card := Fintype.card_coe I
  have hcard_one : ∃ (h : I → ℝ), (∑ i : I, h i • a i.1 = 0) ∧
      (Finset.univ.filter fun i : I ↦ h i < 0).card = 1 ∧
      (Finset.univ.filter fun i : I ↦ 0 < h i).Nonempty := by
    have h1 := hSneg_ne.card_pos
    have h2 := hSpos_ne.card_pos
    rcases (by omega : Sneg.card = 1 ∨ Spos.card = 1) with hsn | hsp
    · exact ⟨g, hgsum, hsn, hSpos_ne⟩
    · refine ⟨-g, ?_, ?_, ?_⟩
      · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero]
      · rw [← hSpos_eq]; exact hsp
      · rcases hSneg_ne with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, neg_pos.mpr (Finset.mem_filter.mp hi).2⟩⟩
  obtain ⟨h, hhsum, hcard1, i₁, hi₁_mem⟩ := hcard_one
  obtain ⟨i₃, hi₃_eq⟩ := Finset.card_eq_one.mp hcard1
  have hi₃_neg : h i₃ < 0 := by
    have hmem : i₃ ∈ Finset.univ.filter fun i : I ↦ h i < 0 := hi₃_eq ▸ Finset.mem_singleton_self i₃
    exact (Finset.mem_filter.mp hmem).2
  have hi₁_pos : 0 < h i₁ := (Finset.mem_filter.mp hi₁_mem).2
  have hi₁_ne : i₁ ≠ i₃ := fun heq ↦ by rw [heq] at hi₁_pos; linarith
  have hnn_ne : ∀ i : I, i ≠ i₃ → 0 ≤ h i := fun i hne ↦ by
    by_contra hlt; push Not at hlt
    have hmem : i ∈ Finset.univ.filter fun i : I ↦ h i < 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [hi₃_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  obtain ⟨p, hpi₃, hpj⟩ := hirr.2.2 i₃.1
  have hsum_xp : ∑ i : I, h i * (a i.1 ⬝ᵥ (x - p)) = 0 := by
    have heq : ∑ i : I, h i * (a i.1 ⬝ᵥ (x - p)) = (∑ i : I, h i • a i.1) ⬝ᵥ (x - p) := by
      simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [heq, hhsum, zero_dotProduct]
  have hdiff_i₃ : a i₃.1 ⬝ᵥ (x - p) = 0 := by
    rw [dotProduct_sub, hxact i₃.1 i₃.2, hpi₃, sub_self]
  have hdiff_ne : ∀ i : I, i ≠ i₃ → 0 < a i.1 ⬝ᵥ (x - p) := fun i hne ↦ by
    have hcoe : i.1 ≠ i₃.1 := fun hval ↦ hne (Subtype.ext hval)
    rw [dotProduct_sub, hxact i.1 i.2]
    linarith [hpj i.1 hcoe]
  have hterm_nn : ∀ i : I, 0 ≤ h i * (a i.1 ⬝ᵥ (x - p)) := fun i ↦ by
    by_cases hne : i = i₃
    · subst hne; simp [hdiff_i₃]
    · exact mul_nonneg (hnn_ne i hne) (hdiff_ne i hne).le
  have hterm_pos : 0 < h i₁ * (a i₁.1 ⬝ᵥ (x - p)) :=
    mul_pos hi₁_pos (hdiff_ne i₁ hi₁_ne)
  have hsum_pos : 0 < ∑ i : I, h i * (a i.1 ⬝ᵥ (x - p)) :=
    Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₁, Finset.mem_univ i₁, hterm_pos⟩
  linarith

/-- Under irredundancy of a decision problem `dm`, any active subset `I` of cardinality at most `3`
at a feasible point `x ∈ dm.feasibleSet` has linearly independent constraint rows. -/
theorem linearIndependent_of_irredundant_active_card_le_three {m n : Type*} [Fintype n]
    {dm : DecisionProblem m n}
    (hirr : Optimization.LatticeFree.IsIrredundantHalfspaceRep
      (fun i ↦ -dm.constraints i) (-dm.rhs))
    {I : Finset m} (hcard : I.card ≤ 3) {x : n → ℝ}
    (hxact : ∀ i ∈ I, (dm.constraints *ᵥ x) i = dm.rhs i) :
    LinearIndependent ℝ (fun i : I ↦ dm.constraints i.1) := by
  have hxact' : ∀ i ∈ I, (-dm.constraints i) ⬝ᵥ x = (-dm.rhs) i := fun i hi ↦ by
    rw [neg_dotProduct, Pi.neg_apply, neg_inj]
    exact hxact i hi
  have hli_neg := linearIndependent_of_irredundant_active_card_le_three_aux hirr hcard hxact'
  have hli : LinearIndependent ℝ (fun i : I ↦ (-1 : ℝ) • (-dm.constraints i.1)) :=
    hli_neg.units_smul (fun _ ↦ (-1 : ℝˣ))
  simpa using hli

/-- For any well-posed clustering problem of dimension `Fintype.card n ≤ 3`, every `SC-LB`
feasible solution automatically satisfies per-$k$ linear independence of the selected active rows.
-/
theorem linearIndependent_selected_of_isMIPLBFeasible_of_card_le_three
    {K L : Type*} {m : K → Type*} {n : Type*} [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (hn : Fintype.card n ≤ 3)
    {M₁ M₂ M₃ : ℝ} {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
    {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hfeas : IsMIPLBFeasible P M₁ M₂ M₃ u v x lam c cPos cNeg z) (k : K) :
    LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1) := by
  classical
  have hcard_le : (Finset.univ.filter fun i ↦ v k i = true).card ≤ 3 :=
    (card_filter_eq_of_sum_boolToReal_eq (v k) (hfeas.sum_v_eq_card k)).trans_le hn
  have hxact : ∀ i ∈ Finset.univ.filter fun i ↦ v k i = true,
      ((P.dm k).constraints *ᵥ x k) i = (P.dm k).rhs i := fun i hi ↦
    hfeas.active_eq (Finset.mem_filter.mp hi).2
  exact (linearIndependent_filter_iff (v k) (P.dm k).constraints).mpr
    (linearIndependent_of_irredundant_active_card_le_three
      (hP.dm_isWellPosed k).isIrredundant hcard_le hxact)

/-- Dimension `n ≤ 3` exactness theorem for `SC-LB` (Proposition 4(ii)): under
well-posedness and `Fintype.card n ≤ 3`, per-$k$ linear independence of active rows holds
automatically, so per-$k$ strict conic membership suffices for `mipObj = mipLBOptVal = scOptVal`. -/
theorem proposition_strict_MIP_eq_of_card_le_three {K L : Type*} {m : K → Type*} {n : Type*}
    [Fintype K] [Fintype L] [Nonempty L] [∀ k, Fintype (m k)] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (hn : Fintype.card n ≤ 3)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃)
    {u : K → L → Bool} {v : (k : K) → m k → Bool} {x : K → (n → ℝ)}
    {lam : (k : K) → (m k → ℝ)} {c cPos cNeg : L → (n → ℝ)} {z : L → (n → Bool)}
    (hopt : IsOptimalMIPLB P p M₁ M₂ M₃ u v x lam c cPos cNeg z)
    (hcone : ∀ ℓ k, u k ℓ = true → c ℓ ∈ LinearProgramming.strictConicHull ℝ
      (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)) :
    mipObj P p x = scOptVal P p ∧ mipLBOptVal P p M₁ M₂ M₃ = scOptVal P p ∧
    IsOptimalSC P p (Finset.univ.filter fun k ↦ u k · = true) c :=
  proposition_strict_MIP_eq hP hM hopt hcone
    (linearIndependent_selected_of_isMIPLBFeasible_of_card_le_three hP hn hopt.1)

/-- Dimension `n ≤ 3` validity of the literal `SC-UB` formulation (Proposition 5):
under well-posedness and `Fintype.card n ≤ 3`, every `IsMIPUBLiteralFeasible` point satisfies
`scOptVal P p ≤ mipObj P p x`, and whenever literal `SC-UB` is feasible,
`scOptVal P p ≤ mipUBLiteralOptVal P p M₁ M₂ M₃ α`. -/
theorem proposition_strict_MIP_ub_literal_of_card_le_three
    {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (hn : Fintype.card n ≤ 3)
    (p : ℝ≥0∞) {M₁ M₂ M₃ α : ℝ} (hα : 0 < α) :
    (∀ u v x lam c cPos cNeg z,
      IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z → scOptVal P p ≤ mipObj P p x) ∧
    ((∃ u v x lam c cPos cNeg z, IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) →
      scOptVal P p ≤ mipUBLiteralOptVal P p M₁ M₂ M₃ α) := by
  have hfeas_le : ∀ u v x lam c cPos cNeg z,
      IsMIPUBLiteralFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z →
        scOptVal P p ≤ mipObj P p x := by
    classical
    obtain ⟨_⟩ := nonempty_fintype K
    intro u v x lam c cPos cNeg z h
    have hli := linearIndependent_selected_of_isMIPLBFeasible_of_card_le_three hP hn h.1
    have hcone : ∀ ℓ k, u k ℓ = true → c ℓ ∈ LinearProgramming.strictConicHull ℝ
        (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1) :=
      fun ℓ k huk ↦ IsMIPUBFeasible.strictConicHull_of_assign ⟨h, hli⟩ hα huk
    obtain ⟨hlb, hub⟩ := scOptVal_le_mipObj_of_strictConic_linearIndep p h.1 hcone hli
    exact hlb.trans hub
  refine ⟨hfeas_le, fun ⟨u, v, x, lam, c, cPos, cNeg, z, h⟩ ↦ ?_⟩
  rw [mipUBLiteralOptVal_def]
  refine le_csInf ⟨mipObj P p x, u, v, x, lam, c, cPos, cNeg, z, h, rfl⟩ ?_
  rintro _ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
  exact hfeas_le u' v' x' lam' c' cPos' cNeg' z' h'

end DimensionThreeThreshold

/-! ### Upper-bound attainment, validity, and same-constraint exactness for `SC-UB` -/

section MIPUpperBound

/-- Existence of an optimal solution to `SC-UB` for finite well-posed problems and `1 ≤ p`
whenever `IsMIPUBFeasible` is nonempty. -/
theorem exists_isOptimalMIPUB {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    {P : ClusteringProblem K L m n} (hP : P.IsWellPosed) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M₁ M₂ M₃ α : ℝ} (hfeas : ∃ u v x lam c cPos cNeg z,
      IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) :
    ∃ u v x lam c cPos cNeg z, IsOptimalMIPUB P p M₁ M₂ M₃ α u v x lam c cPos cNeg z := by
  let Extra : (K → L → Bool) → ((k : K) → m k → Bool) → (L → n → Bool) →
      ((k : K) → m k → ℝ) → Prop :=
    fun _ v _ lam ↦ (∀ k i, boolToReal (v k i) * α ≤ lam k i) ∧
      ∀ k, LinearIndependent ℝ (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1)
  have hExtra_closed : ∀ u v z, IsClosed {lam | Extra u v z lam} := fun _ v _ ↦
    (isClosed_forall_pred (fun k (lam : (k : K) → m k → ℝ) ↦
        ∀ i, boolToReal (v k i) * α ≤ lam k i) fun k ↦
      isClosed_forall_pred (fun i (lam : (k : K) → m k → ℝ) ↦
          boolToReal (v k i) * α ≤ lam k i) fun i ↦
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply k))).inter
      (isClosed_setOf_const _)
  obtain ⟨u₀, v₀, x₀, lam₀, c₀, cPos₀, cNeg₀, z₀, h₀⟩ := hfeas
  obtain ⟨u, v, x, lam, c, cPos, cNeg, z, ⟨hLB, hextra⟩, hmin⟩ :=
    exists_min_of_finite_compact_slices hP p (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
      Extra hExtra_closed ⟨u₀, v₀, x₀, lam₀, c₀, cPos₀, cNeg₀, z₀, h₀.isMIPLBFeasible,
        ⟨h₀.isMIPUBLiteralFeasible.2, h₀.2⟩⟩
  exact ⟨u, v, x, lam, c, cPos, cNeg, z, ⟨⟨hLB, hextra.1⟩, hextra.2⟩,
    fun u' v' x' lam' c' cPos' cNeg' z' h' ↦ hmin u' v' x' lam' c' cPos' cNeg' z'
      ⟨h'.isMIPLBFeasible, ⟨h'.isMIPUBLiteralFeasible.2, h'.2⟩⟩⟩

/-- Upper-bound proposition (Proposition 5): for any `0 < α`, every
`IsMIPUBFeasible` solution bounds `scOptVal P p` from above, and whenever `SC-UB` is feasible,
`scOptVal P p ≤ mipUBOptVal P p M₁ M₂ M₃ α` (for arbitrary `p : ℝ≥0∞`). -/
theorem proposition_strict_MIP_ub {K L : Type*} {m : K → Type*} {n : Type*}
    [Finite K] [Fintype L] [∀ k, Fintype (m k)] [Fintype n]
    (P : ClusteringProblem K L m n) (p : ℝ≥0∞) {M₁ M₂ M₃ α : ℝ} (hα : 0 < α) :
    (∀ u v x lam c cPos cNeg z,
      IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z → scOptVal P p ≤ mipObj P p x) ∧
    ((∃ u v x lam c cPos cNeg z, IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) →
      scOptVal P p ≤ mipUBOptVal P p M₁ M₂ M₃ α) := by
  have hfeas_le : ∀ u v x lam c cPos cNeg z,
      IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z → scOptVal P p ≤ mipObj P p x := by
    classical
    obtain ⟨_⟩ := nonempty_fintype K
    intro u v x lam c cPos cNeg z h
    obtain ⟨hlb, hub⟩ := scOptVal_le_mipObj_of_strictConic_linearIndep p h.isMIPLBFeasible
      (fun ℓ k huk ↦ h.strictConicHull_of_assign hα huk) h.linearIndependent
    exact hlb.trans hub
  refine ⟨hfeas_le, fun ⟨u, v, x, lam, c, cPos, cNeg, z, h⟩ ↦ ?_⟩
  rw [mipUBOptVal_def]; refine le_csInf ⟨mipObj P p x, u, v, x, lam, c, cPos, cNeg, z, h, rfl⟩ ?_
  rintro _ ⟨u', v', x', lam', c', cPos', cNeg', z', h', rfl⟩
  exact hfeas_le u' v' x' lam' c' cPos' cNeg' z' h'

/-- When all decision makers share a common well-posed decision problem `dm₀` and `(M₁, M₂, M₃)`
is sufficient, there exists `α > 0` for which `SC-UB` is feasible and exact
(`mipUBOptVal P p M₁ M₂ M₃ α = scOptVal P p`, valid for any `p : ℝ≥0∞`). -/
theorem exists_pos_alpha_mipUB_exact_of_same_constraints {K L m₀ n : Type*}
    [Finite K] [Nonempty K] [Fintype L] [Nonempty L] [Fintype m₀] [Fintype n] [Nonempty n]
    {P : ClusteringProblem K L (fun _ ↦ m₀) n} (hP : P.IsWellPosed) (p : ℝ≥0∞)
    {dm₀ : DecisionProblem m₀ n} (hsame : ∀ k, P.dm k = dm₀)
    {M₁ M₂ M₃ : ℝ} (hM : IsSufficientBigM P M₁ M₂ M₃) :
    ∃ α > 0,
      (∃ u v x lam c cPos cNeg z, IsMIPUBFeasible P M₁ M₂ M₃ α u v x lam c cPos cNeg z) ∧
      mipUBOptVal P p M₁ M₂ M₃ α = scOptVal P p := by
  classical
  obtain ⟨_⟩ := nonempty_fintype K
  obtain ⟨G, c, x, y, hopt, hkkt, hobj_eq, hworst_eq, _, hℓ_prop⟩ :=
    corollary_same_constraints hP p hsame
  choose I hI_card hI_li hI_mem _ using hℓ_prop
  have hfeasSC := hopt.isSCFeasible; have hpart := hfeasSC.isClusterPartition
  choose cPos cNeg z hDecomp using
    fun ℓ : L ↦ exists_isL1Decomp_of_mem_unitSphereL1 (hfeasSC.mem_unitSphereL1 ℓ)
  let u : K → L → Bool := fun k ℓ ↦ decide (assignOfPartition hpart k = ℓ)
  let Ik : K → Finset m₀ := fun k ↦ I (assignOfPartition hpart k)
  let v : K → m₀ → Bool := fun k i ↦ decide (i ∈ Ik k)
  let T : Finset (K × m₀) := Finset.univ.filter fun q ↦ v q.1 q.2 = true
  have hT_ne : T.Nonempty := by
    obtain ⟨k₀⟩ := ‹Nonempty K›
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
      (by rw [hI_card]; exact Fintype.card_pos : 0 < (Ik k₀).card)
    exact ⟨⟨k₀, i₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v, hi₀]⟩⟩
  let α : ℝ := T.inf' hT_ne fun q ↦ y q.1 q.2
  have hα_pos : 0 < α := by
    rw [Finset.lt_inf'_iff]; intro q hq
    have hvq : q.2 ∈ Ik q.1 := by simpa [T, v] using hq
    exact (hI_mem _ q.1 (assignOfPartition_spec hpart q.1)).2.2.2.1 q.2 hvq
  have hIk_li : ∀ k, LinearIndependent ℝ (fun i : Ik k ↦ (P.dm k).constraints i.1) := fun k ↦ by
    simpa [hsame k] using hI_li (assignOfPartition hpart k)
  have hIk_act : ∀ k, ∀ i ∈ Ik k, ((P.dm k).constraints *ᵥ x k) i = (P.dm k).rhs i :=
    fun k i hi ↦ by simpa [hsame k] using (hI_mem _ k (assignOfPartition_spec hpart k)).2.2.1 i hi
  have hv_iff : ∀ k i, v k i = true ↔ i ∈ Ik k := fun k i ↦ by simp only [v, decide_eq_true_eq]
  have hfeasLB : IsMIPLBFeasible P M₁ M₂ M₃ u v x y c cPos cNeg z :=
    isMIPLBFeasible_of_kkt_active_basis hM hfeasSC hkkt
      (fun k ↦ hI_card (assignOfPartition hpart k)) hIk_li hIk_act
      (fun k i hi ↦ (hI_mem _ k (assignOfPartition_spec hpart k)).2.2.2.2 i hi)
      u v (fun k ℓ ↦ by simp [u]) hv_iff hDecomp
  have hα_le : ∀ k i, boolToReal (v k i) * α ≤ y k i := fun k i ↦ by
    by_cases hvi : v k i = true
    · rw [hvi, boolToReal_true, one_mul]
      exact Finset.inf'_le (f := fun q : K × m₀ ↦ y q.1 q.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, i), hvi⟩)
    · rw [Bool.eq_false_iff.mpr hvi, boolToReal_false, zero_mul]; exact hfeasLB.lam_nonneg k i
  have hli_v : ∀ k, LinearIndependent ℝ
      (fun i : {i // v k i = true} ↦ (P.dm k).constraints i.1) :=
    fun k ↦ (linearIndependent_subtype_congr (hv_iff k) (P.dm k).constraints).mpr (hIk_li k)
  have hfeasUB : IsMIPUBFeasible P M₁ M₂ M₃ α u v x y c cPos cNeg z := ⟨⟨hfeasLB, hα_le⟩, hli_v⟩
  have hmip_eq : mipObj P p x = scOptVal P p := by
    rw [← scKKTObj_eq_mipObj p P hpart x, hobj_eq, hworst_eq]
  have hle_ub : mipUBOptVal P p M₁ M₂ M₃ α ≤ scOptVal P p := by
    rw [mipUBOptVal_def, ← hmip_eq]
    refine csInf_le ⟨0, ?_⟩ ⟨u, v, x, y, c, cPos, cNeg, z, hfeasUB, rfl⟩
    rintro _ ⟨_, _, x', _, _, _, _, _, _, rfl⟩; exact mipObj_nonneg P p x'
  have hge_ub :=
    (proposition_strict_MIP_ub P p hα_pos).2 ⟨u, v, x, y, c, cPos, cNeg, z, hfeasUB⟩
  exact ⟨α, hα_pos, ⟨u, v, x, y, c, cPos, cNeg, z, hfeasUB⟩, le_antisymm hle_ub hge_ub⟩

end MIPUpperBound

end OptimalityClustering

end Papers.arxiv_2107_05351
