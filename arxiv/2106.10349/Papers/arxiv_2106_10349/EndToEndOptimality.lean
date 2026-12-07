module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Cameron, Jason Hartford, Taylor
   Lundy, Kevin Leyton-Brown, "The Perils of Learning Before Optimizing", arXiv:2106.10349 (v2),
   https://arxiv.org/abs/2106.10349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubmodularSampling
public import PaperLib.Optimization.StochasticProgramming.HubFlowCorrelation
public import PaperLib.Optimization.StochasticProgramming.PriceOfCorrelation
public import PaperLib.Optimization.StochasticProgramming.SetCoverCorrelation
public import Papers.arxiv_2106_10349.Defs

/-!
# End-to-End Stochastic Optimality and Price-of-Correlation Performance Gaps

End-to-end optimality theorems and worst-case two-stage versus end-to-end gap corollaries under
standard Lean axioms for Cameron, Hartford, Lundy, and Leyton-Brown (*The Perils of Learning
Before Optimizing*, `arXiv:2106.10349v2`).

## Main declarations
- `thm_e2e_opt_min_cost_flow_general`, `thm_e2e_opt_min_cost_flow`: end-to-end optimality for
  two-stage minimum cost flow under general stage costs and linear unit prices.
- `thm_e2e_opt_set_cover`: proxy loss equality and end-to-end optimality for two-stage stochastic
  set cover over pairwise disjoint item blocks.
- `submodularMultilinearProxy`, `thm_e2e_opt_monotone_submodular`: multilinear proxy, expectation
  matching, and end-to-end optimality for monotone (hence monotone submodular) cost functions.
- `cor_poc_e2e_min_cost_flow`, `cor_poc_e2e_set_cover`, `cor_poc_e2e_monotone_submodular`:
  worst-case gap bounds $\Omega(2^d)$, $\Omega(\sqrt{d} \log(\log d) / \log d)$, and
  $1 / C \to e / (e - 1)$.

## Source correspondence
Corresponds to `main.tex` (`\ref{thm:e2e-opt}` and Section 3
Corollary in `arXiv:2106.10349v2`) and `appendix.tex` (proofs of
`\ref{thm:e2e-opt}` parts (i), (ii), and (iii)).

## Formalization Notes
Section 3 Corollary (iii) (`main.tex:219` in `arXiv:2106.10349v2`) writes $\Omega(e/(1-e)) < 0$
instead of $e / (e - 1) > 1$ (Agrawal et al. 2012, Example 3); `cor_poc_e2e_monotone_submodular`
proves the exact limit $1 / C \to e / (e - 1)$ (see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2106_10349

/-! ### 1. End-to-End Optimality for Two-Stage Minimum Cost Flow (`thm:e2e-opt` (i)) -/

section MinCostFlowOptimality

private lemma card_filter_lt_eq {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ decide (i.val < m))).card = m := by
  let s := Finset.univ.filter (fun i : Fin n ↦ decide (i.val < m))
  have himg : s.image (fun i : Fin n ↦ i.val) = Finset.range m := by
    ext r; simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_range]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hr ↦ ⟨⟨r, lt_of_lt_of_le hr hm⟩, hr, rfl⟩⟩
  rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Fin.ext h), himg, Finset.card_range]

private lemma minCostFlow_strict_proxy_min {n : ℕ} {c1 c2 : ℕ → ℝ} {zStar : ℕ}
    (hzStar : zStar ≤ n) (hc2_zero : c2 0 = 0) (hc1_gt : ∀ z > zStar, c1 zStar < c1 z)
    (hc2_lt : ∀ k, 0 < k → k ≤ zStar → c1 zStar - c1 (zStar - k) < c2 k) :
    let yHat : Fin n → Bool := fun i ↦ decide (i.val < zStar)
    ∀ z ∈ Set.Iic n, z ≠ zStar →
      Optimization.twoStageMinCostFlowLoss c1 c2 yHat zStar <
        Optimization.twoStageMinCostFlowLoss c1 c2 yHat z := by
  intro yHat z _ hne
  rw [Optimization.twoStageMinCostFlowLoss_apply, Optimization.twoStageMinCostFlowLoss_apply,
    card_filter_lt_eq hzStar, Nat.sub_self, hc2_zero, add_zero]
  rcases lt_trichotomy z zStar with hlt | rfl | hgt
  · have hk := hc2_lt (zStar - z) (Nat.sub_pos_of_lt hlt) (Nat.sub_le zStar z)
    rw [Nat.sub_sub_self (le_of_lt hlt)] at hk; linarith
  · exact absurd rfl hne
  · rw [Nat.sub_eq_zero_of_le (le_of_lt hgt), hc2_zero, add_zero]; exact hc1_gt z hgt

/-- For general stage cost functions `c1 c2 : ℕ → ℝ` satisfying `c2 0 = 0`, strict first-stage
growth above `zStar ≤ n`, and second-stage shortage dominance below `zStar`, the deterministic
threshold prediction `yHat i = decide (i.val < zStar)` makes `zStar` the strict unique proxy
minimizer on `Set.Iic n`, and stochastic optimality of `zStar` implies end-to-end optimality. -/
theorem thm_e2e_opt_min_cost_flow_general {n : ℕ} (μ : PMF (Fin n → Bool)) {c1 c2 : ℕ → ℝ}
    {zStar : ℕ} (hzStar : zStar ≤ n) (hc2_zero : c2 0 = 0)
    (hc1_gt : ∀ z > zStar, c1 zStar < c1 z)
    (hc2_lt : ∀ k, 0 < k → k ≤ zStar → c1 zStar - c1 (zStar - k) < c2 k) :
    let yHat : Fin n → Bool := fun i ↦ decide (i.val < zStar)
    let pHat : Fin n → ℝ := Optimization.boolVecToReal yHat
    let loss := Optimization.twoStageMinCostFlowLoss c1 c2
    let multilinearProxy : (Fin n → ℝ) → ℕ → ℝ := fun p z ↦
      Optimization.boolMultilinearExtension (fun y ↦ loss y z) p
    (∀ z ∈ Set.Iic n, z ≠ zStar → loss yHat zStar < loss yHat z) ∧
    IsTwoStageOptimal loss yHat (Set.Iic n) zStar ∧
    (∀ i, pHat i ∈ Set.Icc (0 : ℝ) 1) ∧
    IsTwoStageOptimal multilinearProxy pHat (Set.Iic n) zStar ∧
    (∀ z' ∈ Set.Iic n, IsTwoStageOptimal loss yHat (Set.Iic n) z' →
      z' = zStar ∧ taskLoss μ loss z' = taskLoss μ loss zStar) ∧
    (IsStochasticOptimal μ loss (Set.Iic n) zStar →
      IsEndToEndOptimal μ loss (Set.Iic n) zStar ∧
      ∀ p' : Fin n → ℝ, ∀ z' ∈ Set.Iic n,
        IsTwoStageOptimal multilinearProxy p' (Set.Iic n) z' →
        taskLoss μ loss zStar ≤ taskLoss μ loss z') := by
  intro yHat pHat loss multilinearProxy
  have hStrict := minCostFlow_strict_proxy_min hzStar hc2_zero hc1_gt hc2_lt
  have hProxy : IsTwoStageOptimal loss yHat (Set.Iic n) zStar :=
    isTwoStageOptimal_iff.2 ⟨hzStar, fun w hw ↦
      if hweq : w = zStar then by rw [hweq] else le_of_lt (hStrict w hw hweq)⟩
  have hMultilinProxy : IsTwoStageOptimal multilinearProxy pHat (Set.Iic n) zStar := by
    rw [isTwoStageOptimal_iff]; refine ⟨hzStar, fun w hw ↦ ?_⟩
    dsimp only [multilinearProxy, pHat]
    rw [Optimization.boolMultilinearExtension_boolVecToReal,
      Optimization.boolMultilinearExtension_boolVecToReal]
    exact (isTwoStageOptimal_iff.1 hProxy).2 w hw
  refine ⟨hStrict, hProxy, Optimization.boolVecToReal_mem_Icc yHat, hMultilinProxy,
    fun z' hz' hOpt ↦ ?_, fun hStoch ↦ ⟨isEndToEndOptimal_iff.2
      ⟨hzStar, ⟨yHat, hProxy⟩, fun _ z' hz' _ ↦ (isStochasticOptimal_iff.1 hStoch).2 z' hz'⟩,
      fun _ z' hz' _ ↦ (isStochasticOptimal_iff.1 hStoch).2 z' hz'⟩⟩
  have hEq : z' = zStar := by
    by_contra hne
    exact (hStrict z' hz' hne).not_ge ((isTwoStageOptimal_iff.1 hOpt).2 zStar hzStar)
  exact ⟨hEq, congrArg (taskLoss μ loss) hEq⟩

/-- Under linear unit hub-capacity prices `0 < c1_unit < c2_unit`, every stochastically optimal
first-stage capacity `zStar ∈ Set.Iic n` for two-stage minimum cost flow is end-to-end optimal. -/
theorem thm_e2e_opt_min_cost_flow {n : ℕ} {c1_unit c2_unit : ℝ} (hc1 : 0 < c1_unit)
    (hc12 : c1_unit < c2_unit) (μ : PMF (Fin n → Bool)) {zStar : ℕ}
    (hzStar_mem : zStar ∈ Set.Iic n)
    (hzStar : IsStochasticOptimal μ
      (Optimization.twoStageMinCostFlowLoss (fun z ↦ c1_unit * (z : ℝ))
        (fun x ↦ c2_unit * (x : ℝ))) (Set.Iic n) zStar) :
    IsEndToEndOptimal μ
      (Optimization.twoStageMinCostFlowLoss (fun z ↦ c1_unit * (z : ℝ))
        (fun x ↦ c2_unit * (x : ℝ))) (Set.Iic n) zStar := by
  refine ((thm_e2e_opt_min_cost_flow_general μ hzStar_mem (by simp)
    (fun z hz ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hz) hc1) (fun k hk hk_le ↦ ?_)).2.2.2.2.2
    hzStar).1
  have hsub : c1_unit * (zStar : ℝ) - c1_unit * ((zStar - k : ℕ) : ℝ) = c1_unit * (k : ℝ) := by
    rw [Nat.cast_sub hk_le]; ring
  rw [hsub]; exact mul_lt_mul_of_pos_right hc12 (Nat.cast_pos.mpr hk)

end MinCostFlowOptimality

/-! ### 2. End-to-End Optimality for Two-Stage Stochastic Set Cover (`thm:e2e-opt` (ii)) -/

section SetCoverOptimality

private lemma max'_image_le_iff {k : ℕ} [NeZero k] (f : Fin k → ℕ) (m : ℕ) :
    (Finset.univ.image f).max' (Finset.image_nonempty.mpr Finset.univ_nonempty) ≤ m ↔
      ∀ i : Fin k, f i ≤ m := by rw [Finset.max'_le_iff]; simp
private lemma le_max'_image {k : ℕ} [NeZero k] (f : Fin k → ℕ) (i : Fin k) :
    f i ≤ (Finset.univ.image f).max' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
private def setCoverUncov {k n : ℕ} [NeZero k] (S : Fin k → Finset (Fin n))
    (y : Fin n → Bool) (z : Fin k → Bool) : ℕ :=
  (Finset.univ.image (fun i : Fin k ↦
    if z i then 0 else ((S i).filter (fun j ↦ y j)).card)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
private lemma twoStageSetCoverLoss_eq_uncov {k n : ℕ} [NeZero k] (S : Fin k → Finset (Fin n))
    (c1 c2 : ℝ) (y : Fin n → Bool) (z : Fin k → Bool) :
    Optimization.twoStageSetCoverLoss S c1 c2 y z =
      (∑ i : Fin k, if z i then c1 else 0) + c2 * (setCoverUncov S y z : ℝ) := by
  rw [Optimization.twoStageSetCoverLoss_apply]; rfl

private lemma card_filter_setCover_yHat {k n : ℕ} (S : Fin k → Finset (Fin n))
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) (zStar : Fin k → Bool) (i : Fin k) :
    ((S i).filter (fun j ↦ decide (∃ i', zStar i' = true ∧ j ∈ S i'))).card =
      if zStar i then (S i).card else 0 := by
  cases hzi : zStar i
  · have hempty : (S i).filter (fun j ↦ decide (∃ i', zStar i' = true ∧ j ∈ S i')) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j hj ↦ by
        simp only [decide_eq_true_eq, not_exists, not_and]; intro i' hi' hj'
        exact Finset.disjoint_left.mp
          (hS (fun h ↦ by subst h; exact Bool.noConfusion (hzi.symm.trans hi'))) hj hj'
    rw [hempty, Finset.card_empty]; rfl
  · rw [Finset.filter_eq_self.mpr fun j hj ↦ decide_eq_true ⟨i, hzi, hj⟩]; simp

/-- For pairwise disjoint subsets `S : Fin k → Finset (Fin n)` and stage prices `0 < c1 ≤ c2`,
if `zStar` minimizes `taskLoss μ (Optimization.twoStageSetCoverLoss S c1 c2)`, setting
`yHat j = decide (∃ i, zStar i = true ∧ j ∈ S i)` (and `pHat = boolVecToReal yHat ∈ [0, 1]^n`)
makes `zStar` proxy-optimal and end-to-end optimal under both deterministic Boolean and multilinear
probability proxies, and every proxy minimizer `z'` at `yHat` achieves the same optimal task loss.
-/
theorem thm_e2e_opt_set_cover {k n : ℕ} [NeZero k] (S : Fin k → Finset (Fin n))
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 ≤ c2)
    (μ : PMF (Fin n → Bool)) {zStar : Fin k → Bool}
    (hzStar : IsStochasticOptimal μ (Optimization.twoStageSetCoverLoss S c1 c2) Set.univ zStar) :
    let loss := Optimization.twoStageSetCoverLoss S c1 c2
    let yHat : Fin n → Bool := fun j ↦ decide (∃ i, zStar i = true ∧ j ∈ S i)
    let pHat : Fin n → ℝ := Optimization.boolVecToReal yHat
    let multilinearProxy : (Fin n → ℝ) → (Fin k → Bool) → ℝ := fun p z ↦
      Optimization.boolMultilinearExtension (fun y ↦ loss y z) p
    IsTwoStageOptimal loss yHat Set.univ zStar ∧
    IsEndToEndOptimal μ loss Set.univ zStar ∧
    (∀ i, pHat i ∈ Set.Icc (0 : ℝ) 1) ∧
    IsTwoStageOptimal multilinearProxy pHat Set.univ zStar ∧
    (∀ p' : Fin n → ℝ, ∀ z' : Fin k → Bool,
      IsTwoStageOptimal multilinearProxy p' Set.univ z' →
      taskLoss μ loss zStar ≤ taskLoss μ loss z') ∧
    (∀ z' : Fin k → Bool, IsTwoStageOptimal loss yHat Set.univ z' →
      taskLoss μ loss z' = taskLoss μ loss zStar) := by
  intro loss yHat pHat multilinearProxy
  have hc2_nonneg : 0 ≤ c2 := le_trans (le_of_lt hc1) hc12
  have huncov_star : setCoverUncov S yHat zStar = 0 := by
    rw [← Nat.le_zero, setCoverUncov, max'_image_le_iff]; intro i
    rw [card_filter_setCover_yHat S hS zStar i]; cases zStar i <;> simp
  have huncov_tri : ∀ (y : Fin n → Bool) (z' : Fin k → Bool),
      setCoverUncov S y z' ≤ setCoverUncov S y zStar + setCoverUncov S yHat z' := fun y z' ↦ by
    rw [setCoverUncov, max'_image_le_iff]; intro i; cases hzi' : z' i
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases hzis : zStar i
      · have hle := le_max'_image
          (fun j : Fin k ↦ if zStar j then 0 else ((S j).filter (fun x ↦ y x)).card) i
        change (if zStar i then 0 else ((S i).filter (fun x ↦ y x)).card) ≤
          setCoverUncov S y zStar at hle
        rw [hzis] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle; omega
      · have h1 := Finset.card_filter_le (S i) (fun j ↦ y j)
        have h2 := le_max'_image
          (fun j : Fin k ↦ if z' j then 0 else ((S j).filter (fun x ↦ yHat x)).card) i
        change (if z' i then 0 else ((S i).filter (fun x ↦ yHat x)).card) ≤
          setCoverUncov S yHat z' at h2
        rw [hzi', card_filter_setCover_yHat S hS zStar i, hzis] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2; omega
    · exact Nat.zero_le _
  have hPointDiff : ∀ (y : Fin n → Bool) (z' : Fin k → Bool),
      loss y z' - loss y zStar ≤ loss yHat z' - loss yHat zStar := fun y z' ↦ by
    dsimp only [loss]; simp_rw [twoStageSetCoverLoss_eq_uncov]
    rw [huncov_star, Nat.cast_zero, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_left (by exact_mod_cast huncov_tri y z' :
      (setCoverUncov S y z' : ℝ) ≤
        (setCoverUncov S y zStar : ℝ) + (setCoverUncov S yHat z' : ℝ)) hc2_nonneg
    linarith
  have hProxyStar : IsTwoStageOptimal loss yHat Set.univ zStar := by
    rw [isTwoStageOptimal_iff]; refine ⟨Set.mem_univ zStar, fun z' _ ↦ ?_⟩
    by_contra! hlt
    have hSumConst : (∑ y : Fin n → Bool, (μ y).toReal * (loss yHat z' - loss yHat zStar)) =
        loss yHat z' - loss yHat zStar :=
      (Optimization.pmfExpect_eq_sum μ (fun _ ↦ _)).symm.trans (Optimization.pmfExpect_const μ _)
    have hTaskDiff : taskLoss μ loss z' - taskLoss μ loss zStar ≤
        loss yHat z' - loss yHat zStar := by
      rw [taskLoss_eq_sum, taskLoss_eq_sum, ← Finset.sum_sub_distrib, ← hSumConst]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hPointDiff y z') ENNReal.toReal_nonneg
    linarith [(isStochasticOptimal_iff.1 hzStar).2 z' (Set.mem_univ z')]
  have hMultilinStar : IsTwoStageOptimal multilinearProxy pHat Set.univ zStar := by
    rw [isTwoStageOptimal_iff]; refine ⟨Set.mem_univ zStar, fun w hw ↦ ?_⟩
    dsimp only [multilinearProxy, pHat]
    rw [Optimization.boolMultilinearExtension_boolVecToReal,
      Optimization.boolMultilinearExtension_boolVecToReal]
    exact (isTwoStageOptimal_iff.1 hProxyStar).2 w hw
  have hProxyEq : ∀ z' : Fin k → Bool, IsTwoStageOptimal loss yHat Set.univ z' →
      taskLoss μ loss z' = taskLoss μ loss zStar := fun z' hz' ↦ by
    have hsurr_le : loss yHat z' ≤ loss yHat zStar :=
      (isTwoStageOptimal_iff.1 hz').2 zStar (Set.mem_univ zStar)
    refine le_antisymm ?_ ((isStochasticOptimal_iff.1 hzStar).2 z' (Set.mem_univ z'))
    rw [taskLoss_eq_sum, taskLoss_eq_sum]
    exact Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (by linarith [hPointDiff y z']) ENNReal.toReal_nonneg
  exact ⟨hProxyStar, isEndToEndOptimal_iff.2 ⟨Set.mem_univ zStar, ⟨yHat, hProxyStar⟩,
    fun _ z' _ _ ↦ (isStochasticOptimal_iff.1 hzStar).2 z' (Set.mem_univ z')⟩,
    Optimization.boolVecToReal_mem_Icc yHat, hMultilinStar,
    fun _ z' _ ↦ (isStochasticOptimal_iff.1 hzStar).2 z' (Set.mem_univ z'), hProxyEq⟩

end SetCoverOptimality

/-! ### 3. End-to-End Optimality for Monotone Submodular Minimization (`thm:e2e-opt` (iii)) -/

section SubmodularMinOptimality

/-- Multilinear proxy objective for two-stage submodular cost minimization, evaluating the
multilinear extension of `y ↦ Optimization.twoStageSubmodularMinLoss c C y z` at `p`. -/
noncomputable def submodularMultilinearProxy {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ)
    (p : Fin n → ℝ) (z : Bool) : ℝ :=
  Optimization.boolMultilinearExtension (fun y ↦ Optimization.twoStageSubmodularMinLoss c C y z) p
theorem submodularMultilinearProxy_def {n : ℕ} (c : Finset (Fin n) → ℝ) (C : ℝ) :
    submodularMultilinearProxy c C = fun p z ↦
      Optimization.boolMultilinearExtension
        (fun y ↦ Optimization.twoStageSubmodularMinLoss c C y z) p := by rfl
@[simp, grind =] theorem submodularMultilinearProxy_apply {n : ℕ} (c : Finset (Fin n) → ℝ)
    (C : ℝ) (p : Fin n → ℝ) (z : Bool) :
    submodularMultilinearProxy c C p z =
      Optimization.boolMultilinearExtension
        (fun y ↦ Optimization.twoStageSubmodularMinLoss c C y z) p := by rfl

private lemma sum_pmf_const {α : Type*} [Fintype α] (μ : PMF α) (v : ℝ) :
    (∑ x : α, (μ x).toReal * v) = v :=
  (Optimization.pmfExpect_eq_sum μ (fun _ ↦ v)).symm.trans (Optimization.pmfExpect_const μ v)

private lemma exists_bernoulliProd_expect_eq_of_monotone {n : ℕ} (c : Finset (Fin n) → ℝ)
    (hc : Monotone c) (μ : PMF (Fin n → Bool)) :
    ∃ (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1),
      (∑ y : Fin n → Bool,
        (Optimization.bernoulliProdPMF p hp y).toReal * c (Finset.univ.filter (fun i ↦ y i))) =
      ∑ y : Fin n → Bool, (μ y).toReal * c (Finset.univ.filter (fun i ↦ y i)) := by
  cases n with
  | zero =>
    let p : Fin 0 → ℝ := Optimization.boolVecToReal Fin.elim0
    have hp := Optimization.boolVecToReal_mem_Icc Fin.elim0
    refine ⟨p, hp, ?_⟩; rw [← Optimization.pmfExpect_eq_sum,
      ← Optimization.boolMultilinearExtension_eq_pmfExpect_bernoulliProdPMF p hp,
      Optimization.boolMultilinearExtension_boolVecToReal]
    simp_rw [show ∀ y : Fin 0 → Bool, Finset.univ.filter (fun i : Fin 0 ↦ y i) = ∅ from
      fun _ ↦ Finset.eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i]; rw [sum_pmf_const]
  | succ m =>
    let E_true := ∑ y : Fin (m + 1) → Bool, (μ y).toReal * c (Finset.univ.filter (fun i ↦ y i))
    have hle_empty : c ∅ ≤ E_true := (sum_pmf_const μ (c ∅)).symm.trans_le (Finset.sum_le_sum
      fun y _ ↦ mul_le_mul_of_nonneg_left (hc (Finset.empty_subset _)) ENNReal.toReal_nonneg)
    have hle_univ : E_true ≤ c Finset.univ := (Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (hc (Finset.subset_univ _)) ENNReal.toReal_nonneg).trans_eq
      (sum_pmf_const μ _)
    rcases eq_or_lt_of_le hle_univ with heq_univ | hlt_univ
    · let yAll : Fin (m + 1) → Bool := fun _ ↦ true
      let p := Optimization.boolVecToReal yAll; have hp := Optimization.boolVecToReal_mem_Icc yAll
      refine ⟨p, hp, ?_⟩; rw [← Optimization.pmfExpect_eq_sum,
        ← Optimization.boolMultilinearExtension_eq_pmfExpect_bernoulliProdPMF p hp,
        Optimization.boolMultilinearExtension_boolVecToReal]
      simp only [yAll, Finset.filter_true_of_mem (fun _ _ ↦ trivial)]; exact heq_univ.symm
    · let S_idx : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ c (Finset.Iio i) ≤ E_true)
      have h0_mem : (0 : Fin (m + 1)) ∈ S_idx := by
        simp [S_idx, show Finset.Iio (0 : Fin (m + 1)) = ∅ by ext j; simp, hle_empty]
      let i₀ : Fin (m + 1) := S_idx.max' ⟨0, h0_mem⟩
      have hi₀_le : c (Finset.Iio i₀) ≤ E_true :=
        (Finset.mem_filter.mp (Finset.max'_mem S_idx ⟨0, h0_mem⟩)).2
      have hlt_Iic : E_true < c (Finset.Iic i₀) := by
        by_cases hlast : i₀ = Fin.last m
        · rwa [hlast, show Finset.Iic (Fin.last m) = Finset.univ by ext j; simp [Fin.le_last]]
        · have hi₀_lt : i₀.val < m := lt_of_le_of_ne (Fin.is_le i₀) (Fin.val_ne_of_ne hlast)
          let i₁ : Fin (m + 1) := ⟨i₀.val + 1, by omega⟩
          have hi₁_not : i₁ ∉ S_idx := fun hm ↦
            (Fin.lt_def.mpr (by simp [i₁]) : i₀ < i₁).not_ge (Finset.le_max' S_idx i₁ hm)
          simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi₁_not
          rwa [show Finset.Iio i₁ = Finset.Iic i₀ by
            ext j; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, i₁]; omega]
            at hi₁_not
      have hdiff_pos : 0 < c (Finset.Iic i₀) - c (Finset.Iio i₀) :=
        sub_pos.mpr (lt_of_le_of_lt hi₀_le hlt_Iic)
      let q : ℝ := (E_true - c (Finset.Iio i₀)) / (c (Finset.Iic i₀) - c (Finset.Iio i₀))
      let p : Fin (m + 1) → ℝ := fun i ↦ if i < i₀ then 1 else if i = i₀ then q else 0
      have hp : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ by
        dsimp only [p]; split_ifs
        exacts [⟨zero_le_one, le_rfl⟩, ⟨div_nonneg (sub_nonneg.mpr hi₀_le) (le_of_lt hdiff_pos),
          (div_le_one hdiff_pos).mpr (by linarith)⟩, ⟨le_rfl, zero_le_one⟩]
      refine ⟨p, hp, ?_⟩
      let yStep : Bool → Fin (m + 1) → Bool := fun b i ↦ if i = i₀ then b else decide (i < i₀)
      have hy_ne : yStep false ≠ yStep true := fun h ↦ by
        have hi := congrFun h i₀; simp [yStep] at hi
      have hfilt_F : Finset.univ.filter (fun i ↦ yStep false i) = Finset.Iio i₀ := by
        ext i; by_cases h : i = i₀ <;> simp [yStep, h]
      have hfilt_T : Finset.univ.filter (fun i ↦ yStep true i) = Finset.Iic i₀ := by
        ext i; rcases lt_trichotomy i i₀ with h | rfl | h
        · simp [yStep, ne_of_lt h, h, le_of_lt h]
        · simp [yStep]
        · simp [yStep, ne_of_gt h, not_lt.mpr (le_of_lt h), not_le.mpr h]
      have hw_step : ∀ b : Bool,
          (Optimization.bernoulliProdPMF p hp (yStep b)).toReal = if b then q else 1 - q :=
        fun b ↦ by
          rw [Optimization.bernoulliProdPMF_apply,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Finset.prod_eq_one fun i hi ↦ by
              by_cases hlt : i < i₀ <;> simp [yStep, p, (Finset.mem_erase.mp hi).1, hlt], mul_one]
          simp [yStep, p]
      have hw_zero : ∀ y ∉ ({yStep false, yStep true} : Finset (Fin (m + 1) → Bool)),
          (Optimization.bernoulliProdPMF p hp y).toReal = 0 := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        obtain ⟨i, hi⟩ := Function.ne_iff.mp
          (show y ≠ yStep (y i₀) by cases hy0 : y i₀ <;> [exact hy.1; exact hy.2])
        have hi_ne : i ≠ i₀ := fun h ↦ hi (by subst h; simp [yStep])
        rw [Optimization.bernoulliProdPMF_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_cases hlt : i < i₀ <;> cases hyi : y i <;> simp_all [yStep, p]
      rw [← Finset.sum_subset
        (Finset.subset_univ ({yStep false, yStep true} : Finset (Fin (m + 1) → Bool)))]
      · rw [Finset.sum_pair hy_ne, hw_step false, hw_step true, hfilt_F, hfilt_T]
        dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]
        field_simp [ne_of_gt hdiff_pos]; ring
      · intro y _ hy; rw [hw_zero y hy, zero_mul]

/-- For any monotone cost function `c : Finset (Fin n) → ℝ` (including every monotone submodular
cost function), fallback penalty `C : ℝ`, and target distribution `μ : PMF (Fin n → Bool)`, chain
interpolation produces marginal probabilities `p ∈ [0, 1]^n` whose multilinear proxy and
product-Bernoulli task loss match `taskLoss μ` at both decisions, making every stochastic optimum
`zStar` end-to-end optimal. -/
theorem thm_e2e_opt_monotone_submodular {n : ℕ} (c : Finset (Fin n) → ℝ) (hc : Monotone c)
    (C : ℝ) (μ : PMF (Fin n → Bool)) :
    let loss := Optimization.twoStageSubmodularMinLoss c C
    (∃ (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1), ∀ z : Bool,
      submodularMultilinearProxy c C p z = taskLoss μ loss z ∧
        taskLoss (Optimization.bernoulliProdPMF p hp) loss z = taskLoss μ loss z) ∧
    (∀ zStar : Bool, IsStochasticOptimal μ loss Set.univ zStar →
      ∃ p : Fin n → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧
        IsTwoStageOptimal (submodularMultilinearProxy c C) p Set.univ zStar ∧
        ∀ p' : Fin n → ℝ, ∀ z' : Bool,
          IsTwoStageOptimal (submodularMultilinearProxy c C) p' Set.univ z' →
          taskLoss μ loss zStar ≤ taskLoss μ loss z') := by
  intro loss; obtain ⟨p, hp, htrue⟩ := exists_bernoulliProd_expect_eq_of_monotone c hc μ
  have hProdMatch : ∀ z : Bool,
      taskLoss (Optimization.bernoulliProdPMF p hp) loss z = taskLoss μ loss z := fun z ↦ by
    cases z
    · rw [taskLoss_apply, taskLoss_apply,
        Optimization.stochasticLoss_twoStageSubmodularMinLoss_false,
        Optimization.stochasticLoss_twoStageSubmodularMinLoss_false]
    · rw [taskLoss_apply, taskLoss_apply,
        Optimization.stochasticLoss_twoStageSubmodularMinLoss_true,
        Optimization.stochasticLoss_twoStageSubmodularMinLoss_true]; exact htrue
  have hProxyMatch : ∀ z : Bool, submodularMultilinearProxy c C p z = taskLoss μ loss z :=
    fun z ↦ by
      rw [submodularMultilinearProxy_apply,
        Optimization.boolMultilinearExtension_eq_pmfExpect_bernoulliProdPMF p hp,
        ← Optimization.stochasticLoss_apply, ← taskLoss_apply]; exact hProdMatch z
  exact ⟨⟨p, hp, fun z ↦ ⟨hProxyMatch z, hProdMatch z⟩⟩, fun zStar hzStar ↦
    ⟨p, hp, (isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn
      (fun w _ ↦ hProxyMatch w)).2 hzStar,
      fun _ z' _ ↦ (isStochasticOptimal_iff.1 hzStar).2 z' (Set.mem_univ z')⟩⟩

end SubmodularMinOptimality

/-! ### 4. Worst-Case Two-Stage vs. End-to-End Performance Gaps (Section 3 Corollary) -/

section WorstCaseGapCorollaries

/-- For every dimension `d ≥ 1`, there exists a correlated Boolean demand distribution `μ` for
two-stage minimum cost flow where `zE2E = d` is end-to-end optimal, `zTwoStage` uniquely
minimizes both the independent-marginal surrogate and the two-stage multilinear proxy on
`Set.Iic d`, and the two-stage-to-end-to-end expected loss ratio is at least `(1 / 4) * 2 ^ d`. -/
theorem cor_poc_e2e_min_cost_flow (d : ℕ) (hd : 1 ≤ d) :
    let c1 : ℕ → ℝ := fun z ↦ (z : ℝ)
    let c2 : ℕ → ℝ := fun x ↦
      if d = 1 then 2 * (x : ℝ) else (3 / 4 : ℝ) * (d : ℝ) ^ d * (x : ℝ)
    let zTwoStage : ℕ := if d = 1 then 1 else d - 1
    let flowLoss := Optimization.twoStageMinCostFlowLoss c1 c2
    let multilinearProxy : (Fin d → ℝ) → ℕ → ℝ := fun p z ↦
      Optimization.boolMultilinearExtension (fun y ↦ flowLoss y z) p
    ∃ (μ : PMF (Fin d → Bool)) (pE2E : Fin d → ℝ),
      IsEndToEndOptimal μ flowLoss (Set.Iic d) d ∧
      (∀ i, pE2E i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsTwoStageOptimal multilinearProxy pE2E (Set.Iic d) d ∧
      (∀ p' : Fin d → ℝ, ∀ z' ∈ Set.Iic d,
        IsTwoStageOptimal multilinearProxy p' (Set.Iic d) z' →
        taskLoss μ flowLoss d ≤ taskLoss μ flowLoss z') ∧
      zTwoStage ∈ Set.Iic d ∧
      (∀ z ∈ Set.Iic d, z ≠ zTwoStage →
        taskLoss (Optimization.indepProductPMF μ) flowLoss zTwoStage <
          taskLoss (Optimization.indepProductPMF μ) flowLoss z) ∧
      IsTwoStageOptimal multilinearProxy
        (Optimization.pmfVecExpect μ Optimization.boolVecToReal) (Set.Iic d) zTwoStage ∧
      (1 / 4 : ℝ) * (2 : ℝ) ^ d ≤ taskLoss μ flowLoss zTwoStage / taskLoss μ flowLoss d := by
  intro c1 c2 zTwoStage flowLoss multilinearProxy
  obtain ⟨μ, hc2_zero, hc1_lt_c2, _, hStochStrict, _, hzTwo_mem, hSurrStrict, hGap⟩ :=
    Optimization.exists_twoStageMinCostFlow_exp_gap d hd
  have hStochOpt : IsStochasticOptimal μ flowLoss (Set.Iic d) d :=
    isStochasticOptimal_iff.2 ⟨Set.mem_Iic.mpr le_rfl,
      fun w hw ↦ if hwd : w = d then by rw [hwd] else by
        rw [taskLoss_apply, taskLoss_apply]; exact le_of_lt (hStochStrict w hw hwd)⟩
  obtain ⟨_, _, hpE2E, hMultilinE2E, _, hE2EAll⟩ :=
    thm_e2e_opt_min_cost_flow_general μ le_rfl hc2_zero (fun z hz ↦ Nat.cast_lt.mpr hz)
      (fun k hk hk_le ↦ by
        have hsub : c1 d - c1 (d - k) = c1 k := by dsimp only [c1]; rw [Nat.cast_sub hk_le]; ring
        rw [hsub]; exact hc1_lt_c2 k hk)
  obtain ⟨hE2E, hDomE2E⟩ := hE2EAll hStochOpt
  have hIndepStrict : ∀ z ∈ Set.Iic d, z ≠ zTwoStage →
      taskLoss (Optimization.indepProductPMF μ) flowLoss zTwoStage <
        taskLoss (Optimization.indepProductPMF μ) flowLoss z := fun z hz hne ↦ by
    rw [← Optimization.prodMarginalPMF_eq_indepProductPMF, taskLoss_apply, taskLoss_apply]
    exact hSurrStrict z hz hne
  have hTwoStageOpt : IsTwoStageOptimal multilinearProxy
      (Optimization.pmfVecExpect μ Optimization.boolVecToReal) (Set.Iic d) zTwoStage :=
    ((lemma_corr_gap μ flowLoss (Set.Iic d) (fun _ ↦ zTwoStage) d).1 zTwoStage).2
      (isStochasticOptimal_iff.2 ⟨hzTwo_mem, fun w hw ↦
        if hwEq : w = zTwoStage then by rw [hwEq] else le_of_lt (hIndepStrict w hw hwEq)⟩)
  refine ⟨μ, Optimization.boolVecToReal (fun i ↦ decide (i.val < d)), hE2E, hpE2E, hMultilinE2E,
    hDomE2E, hzTwo_mem, hIndepStrict, hTwoStageOpt, ?_⟩
  rwa [Optimization.priceOfCorrelation_apply, ← taskLoss_apply, ← taskLoss_apply] at hGap

/-- For every block count `k ≥ 16` (`d = k ^ 2`), there exists a pairwise disjoint block partition
`S` of `Fin d` into `k` subsets of size `k` and a correlated Boolean demand distribution `μ` with
end-to-end optimal solution `zE2E` (under both deterministic Boolean and `[0, 1]^d` multilinear
proxies) and nonempty two-stage optimal solutions such that every two-stage multilinear-proxy
optimal solution `zTwoStage` at the marginal mean incurs true expected loss at least
`(1 / 16) * (sqrt d * log (log d) / log d)` times the end-to-end optimal loss. -/
theorem cor_poc_e2e_set_cover (k : ℕ) (hk : 16 ≤ k) :
    let d : ℕ := k * k; let c1 : ℝ := 1
    let c2 : ℝ := (k : ℝ) * Real.log (Real.log k) / (4 * Real.log k)
    ∃ (S : Fin k → Finset (Fin d)) (μ : PMF (Fin d → Bool)) (zE2E : Fin k → Bool)
      (pE2E : Fin d → ℝ),
      let loss := @Optimization.twoStageSetCoverLoss k d ⟨by omega⟩ S c1 c2
      let multilinearProxy : (Fin d → ℝ) → (Fin k → Bool) → ℝ := fun p z ↦
        Optimization.boolMultilinearExtension (fun y ↦ loss y z) p
      let yMean := Optimization.pmfVecExpect μ Optimization.boolVecToReal
      (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin k, (S i).card = k) ∧ Finset.univ.biUnion S = Finset.univ ∧
      IsEndToEndOptimal μ loss Set.univ zE2E ∧
      (∀ i, pE2E i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsTwoStageOptimal multilinearProxy pE2E Set.univ zE2E ∧
      (∀ p' : Fin d → ℝ, ∀ z' : Fin k → Bool,
        IsTwoStageOptimal multilinearProxy p' Set.univ z' →
        taskLoss μ loss zE2E ≤ taskLoss μ loss z') ∧
      (∀ zTwoStage : Fin k → Bool,
        IsTwoStageOptimal multilinearProxy yMean Set.univ zTwoStage ↔
          IsStochasticOptimal (Optimization.indepProductPMF μ) loss Set.univ zTwoStage) ∧
      (∃ zTwoStage : Fin k → Bool,
        IsTwoStageOptimal multilinearProxy yMean Set.univ zTwoStage) ∧
      ∀ zTwoStage : Fin k → Bool,
        IsTwoStageOptimal multilinearProxy yMean Set.univ zTwoStage →
        (1 / 16 : ℝ) * (Real.sqrt d * Real.log (Real.log d) / Real.log d) ≤
          taskLoss μ loss zTwoStage / taskLoss μ loss zE2E := by
  intro d c1 c2; have hk_ne : NeZero k := ⟨by omega⟩
  obtain ⟨S, μ, hS_disj, hS_card, hc1_lt_c2, _, _, _, hGap⟩ :=
    Optimization.exists_twoStageSetCover_gap k hk
  let loss := Optimization.twoStageSetCoverLoss S c1 c2
  let multilinearProxy : (Fin d → ℝ) → (Fin k → Bool) → ℝ := fun p z ↦
    Optimization.boolMultilinearExtension (fun y ↦ loss y z) p
  let yMean := Optimization.pmfVecExpect μ Optimization.boolVecToReal
  have hS_union : Finset.univ.biUnion S = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hS_disj hij)]
    simp [hS_card])
  obtain ⟨zStar, _, hzStar_min⟩ :=
    Finset.exists_min_image Finset.univ (taskLoss μ loss) Finset.univ_nonempty
  have hzStar_opt : IsStochasticOptimal μ loss Set.univ zStar :=
    isStochasticOptimal_iff.2 ⟨Set.mem_univ zStar, fun w _ ↦ hzStar_min w (Finset.mem_univ w)⟩
  obtain ⟨_, hzStar_e2e, hpE2E, hMultilinE2E, hDomE2E, _⟩ :=
    thm_e2e_opt_set_cover S hS_disj zero_lt_one (le_of_lt hc1_lt_c2) μ hzStar_opt
  have hTwoIff : ∀ zTwoStage : Fin k → Bool,
      IsTwoStageOptimal multilinearProxy yMean Set.univ zTwoStage ↔
        IsStochasticOptimal (Optimization.indepProductPMF μ) loss Set.univ zTwoStage :=
    (lemma_corr_gap μ loss Set.univ (fun _ ↦ zStar) zStar).1
  obtain ⟨zTwo₀, _, hzTwo₀_min⟩ :=
    Finset.exists_min_image Finset.univ (multilinearProxy yMean) Finset.univ_nonempty
  have hzTwo₀_opt : IsTwoStageOptimal multilinearProxy yMean Set.univ zTwo₀ :=
    isTwoStageOptimal_iff.2 ⟨Set.mem_univ zTwo₀, fun w _ ↦ hzTwo₀_min w (Finset.mem_univ w)⟩
  refine ⟨S, μ, zStar, Optimization.boolVecToReal (fun j ↦ decide (∃ i, zStar i = true ∧ j ∈ S i)),
    hS_disj, hS_card, hS_union, hzStar_e2e, hpE2E, hMultilinE2E, hDomE2E, hTwoIff,
    ⟨zTwo₀, hzTwo₀_opt⟩, fun zTwoStage hzTwo ↦ ?_⟩
  have hzIndep : IsStochasticOptimal (Optimization.indepProductPMF μ) loss Set.univ zTwoStage :=
    (hTwoIff zTwoStage).1 hzTwo
  have hBound := hGap zStar zTwoStage (by rw [← isStochasticOptimal_def]; exact hzStar_opt)
    (by rw [Optimization.prodMarginalPMF_eq_indepProductPMF, ← isStochasticOptimal_def]
        exact hzIndep)
  rwa [Optimization.priceOfCorrelation_apply, ← taskLoss_apply, ← taskLoss_apply] at hBound

/-- For every dimension `d ≥ 2`, the coverage-indicator cost `c S = if S.Nonempty then 1 else 0`
is monotone and submodular, and there exists a correlated Boolean distribution `μ` where `false`
is end-to-end optimal with true loss `C`, `true` uniquely minimizes the two-stage multilinear
proxy at the marginal mean with true loss `1`, and the ratio `1 / C` converges to
`e / (e - 1)` as `d → ∞`. -/
theorem cor_poc_e2e_monotone_submodular (d : ℕ) (hd : 2 ≤ d) :
    let c : Finset (Fin d) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
    let C : ℝ := 1 - (1 - 1 / (d : ℝ)) ^ d + (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ d
    Monotone c ∧ TauCeti.IsSubmodular c ∧
    (∃ (μ : PMF (Fin d → Bool)) (p : Fin d → ℝ),
      let loss := Optimization.twoStageSubmodularMinLoss c C
      let yMean := Optimization.pmfVecExpect μ Optimization.boolVecToReal
      (∀ i, p i ∈ Set.Icc 0 1) ∧ IsEndToEndOptimal μ loss Set.univ false ∧
      IsTwoStageOptimal (submodularMultilinearProxy c C) p Set.univ false ∧
      (∀ p' : Fin d → ℝ, ∀ z' : Bool,
        IsTwoStageOptimal (submodularMultilinearProxy c C) p' Set.univ z' →
        taskLoss μ loss false ≤ taskLoss μ loss z') ∧
      taskLoss μ loss false = C ∧
      IsTwoStageOptimal (submodularMultilinearProxy c C) yMean Set.univ true ∧
      submodularMultilinearProxy c C yMean true < submodularMultilinearProxy c C yMean false ∧
      taskLoss μ loss true = 1 ∧ taskLoss μ loss true / taskLoss μ loss false = 1 / C) ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 : ℝ) / (1 - (1 - 1 / (n : ℝ)) ^ n + (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n))
      Filter.atTop (nhds (Real.exp 1 / (Real.exp 1 - 1))) := by
  intro c C
  obtain ⟨hc_mono, hc_sub,
    ⟨μ, _, hFalseLt, hFalseVal, hSurrTrueLt, hTrueVal, hRatio⟩, hTendsto⟩ :=
    Optimization.exists_submodularMin_gap d hd
  let loss := Optimization.twoStageSubmodularMinLoss c C
  have hFalseLoss : taskLoss μ loss false = C := by rwa [taskLoss_apply]
  have hTrueLoss : taskLoss μ loss true = 1 := by rwa [taskLoss_apply]
  have hStochFalse : IsStochasticOptimal μ loss Set.univ false :=
    isStochasticOptimal_iff.2 ⟨Set.mem_univ false, fun w _ ↦ by
      cases w; exacts [le_rfl, by rw [taskLoss_apply, taskLoss_apply]; exact le_of_lt hFalseLt]⟩
  obtain ⟨p, hp, hProxyFalse, hDomFalse⟩ :=
    (thm_e2e_opt_monotone_submodular c hc_mono C μ).2 false hStochFalse
  have hBoolE2E : IsEndToEndOptimal μ loss Set.univ false := by
    refine isEndToEndOptimal_iff.2 ⟨Set.mem_univ false, ⟨fun _ ↦ true, ?_⟩,
      fun _ z' _ _ ↦ (isStochasticOptimal_iff.1 hStochFalse).2 z' (Set.mem_univ z')⟩
    rw [isTwoStageOptimal_iff]; refine ⟨Set.mem_univ false, fun w _ ↦ ?_⟩; cases w
    · exact le_rfl
    · dsimp only [loss]
      rw [Optimization.twoStageSubmodularMinLoss_false,
        Optimization.twoStageSubmodularMinLoss_true]
      have hne : (Finset.univ.filter (fun _ : Fin d ↦ true)).Nonempty := ⟨⟨0, by omega⟩, by simp⟩
      rw [show c (Finset.univ.filter (fun _ : Fin d ↦ true)) = 1 from
        ite_eq_left_iff.mpr fun h ↦ absurd hne h, ← hFalseLoss, ← hTrueLoss, taskLoss_apply,
        taskLoss_apply]
      exact le_of_lt hFalseLt
  let yMean := Optimization.pmfVecExpect μ Optimization.boolVecToReal
  have hMeanEq : ∀ z : Bool, submodularMultilinearProxy c C yMean z =
      Optimization.stochasticLoss (Optimization.prodMarginalPMF μ) loss z := fun z ↦ by
    rw [submodularMultilinearProxy_apply,
      Optimization.boolMultilinearExtension_eq_pmfExpect_indepProductPMF,
      ← Optimization.prodMarginalPMF_eq_indepProductPMF, Optimization.stochasticLoss_apply]
  have hMeanStrict :
      submodularMultilinearProxy c C yMean true < submodularMultilinearProxy c C yMean false := by
    rw [hMeanEq true, hMeanEq false]; exact hSurrTrueLt
  have hMeanOptTrue : IsTwoStageOptimal (submodularMultilinearProxy c C) yMean Set.univ true :=
    isTwoStageOptimal_iff.2 ⟨Set.mem_univ true,
      fun w _ ↦ by cases w; exacts [le_of_lt hMeanStrict, le_rfl]⟩
  refine ⟨hc_mono, hc_sub, ⟨μ, p, hp, hBoolE2E, hProxyFalse, hDomFalse, hFalseLoss,
    hMeanOptTrue, hMeanStrict, hTrueLoss, ?_⟩, hTendsto⟩
  rwa [Optimization.priceOfCorrelation_apply, ← taskLoss_apply, ← taskLoss_apply] at hRatio

end WorstCaseGapCorollaries

end Papers.arxiv_2106_10349
