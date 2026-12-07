module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2107_10492.FalseAlarm
public import Papers.arxiv_2107_10492.ExploreQueue
import all Papers.arxiv_2107_10492.Algorithm
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Bandit Quickest Changepoint Detection: Post-Change Detection Delay Analysis

Formalizes post-change detection delay for $\epsilon$-GCD (`arXiv:2107.10492v3`) under
standard Lean axioms. Main declarations: `maxMarginalKLReal_pos_of_isSeparableChangeSet`,
`goodCoinEvent`, `badExploitEvent`, `excessDelay_gt_subset_badEvents`,
`measureReal_compl_goodCoinEvent_le`, `measureReal_compl_goodCoinEvent_le_exp_div_four`,
`measureReal_compl_goodCoinEvent_le_exp_div_sixteen`, `measureReal_badExploitEvent_le`,
`lintegral_toENNReal_excessDelay_eq_ofReal_integral`,
`toReal_lintegral_toENNReal_excessDelay_eq_integral`,
`EpsGreedyDetector.changeMeasure_stoppingTime_eq_top`,
`EpsGreedyDetector.integrable_untopA_excessDelay`,
`EpsGreedyDetector.integral_excessDelay_le_sharp`,
`EpsGreedyDetector.integral_excessDelay_le`, `EpsGreedyDetector.integral_excessDelay_one_le`,
`EpsGreedyDetector.integral_excessDelay_le_of_fullSupport`,
`mkEpsGreedyLLR_stoppingTime_eq_top_and_integrable`, `epsGreedy_false_alarm_and_detection_delay`,
`epsGreedy_false_alarm_and_detection_delay_of_fullSupport`.

## Source correspondence

- `bqcd_arxiv.tex:616-632`: Theorem 3 ($\epsilon$-GCD
  guarantees).
- `bqcd_arxiv.tex:1156-1255` (`\label{app:detectiondelay}` Steps 2–3,
  `\label{eq:timeboundcond1}`–`\label{eq:tailcond2}`): coin Hoeffding, exploitation Chernoff,
  and tail-sum decoupling bounds. See `Papers/arxiv_2107_10492/README.md#formalization-notes` for
  the exploration support formalization note.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
universe u v
public section

section Preliminaries

/-- Under `IsSeparableChangeSet` and finite `maxMarginalKL`, every `θStar ∈ Θ₁` has
strictly positive real oracle divergence `maxMarginalKLReal Pobs θStar θ₀ > 0`. -/
theorem maxMarginalKLReal_pos_of_isSeparableChangeSet {Θ : Type v} {A X : Type u}
    [MeasurableSpace X] [Fintype A] [Nonempty A] {Pobs : Θ → A → Measure X}
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hfin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤) (hStar : θStar ∈ Θ₁) :
    0 < maxMarginalKLReal Pobs θStar θ₀ := by
  obtain ⟨a, ha⟩ := (isSeparableChangeSet_iff.mp hSep).1 θStar hStar
  exact lt_of_lt_of_le (show 0 < marginalKLReal Pobs θStar θ₀ a by
    rw [marginalKLReal_def, ← marginalKL_def]
    exact ENNReal.toReal_pos ha.ne' (ne_top_of_le_ne_top hfin (le_maxMarginalKL Pobs θStar θ₀ a)))
    (le_maxMarginalKLReal Pobs θStar θ₀ a)

private lemma chernoff_exponent_mono {jStar j μStar L r : ℝ} (hjStar : 0 < jStar)
    (hjj : jStar ≤ j) (hμ : 0 < μStar) (hr : 0 < r) (hL0 : 0 ≤ L) (hLj : L ≤ jStar * μStar) :
    (jStar * μStar - L) ^ 2 / (2 * jStar * r) ≤ (j * μStar - L) ^ 2 / (2 * j * r) := by
  have hj : 0 < j := lt_of_lt_of_le hjStar hjj
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : L ^ 2 ≤ j * jStar * μStar ^ 2 := by
    nlinarith [mul_le_mul hLj (hLj.trans (mul_le_mul_of_nonneg_right hjj hμ.le)) hL0
      (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hjj)) (sub_nonneg.mpr hprod)]

private lemma tsum_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) ∧
      (∑' n : ℕ, Real.exp (-c * (n : ℝ))) = 1 / (1 - Real.exp (-c)) := by
  have heq : (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-c)) ^ n := by
    ext n; rw [← Real.exp_nat_mul]; congr 1; ring
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [heq]
  exact ⟨summable_geometric_of_lt_one (Real.exp_pos _).le hlt,
    by rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hlt, one_div]⟩

private lemma tsum_exp_neg_mul_div_two {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * ((k / 2 : ℕ) : ℝ))) ∧
      (∑' k : ℕ, Real.exp (-c * ((k / 2 : ℕ) : ℝ))) = 2 / (1 - Real.exp (-c)) := by
  have h1 : (fun m : ℕ ↦ Real.exp (-c * (((2 * m) / 2 : ℕ) : ℝ))) =
      fun m : ℕ ↦ Real.exp (-c * (m : ℝ)) := by ext m; simp
  have h2 : (fun m : ℕ ↦ Real.exp (-c * (((2 * m + 1) / 2 : ℕ) : ℝ))) =
      fun m : ℕ ↦ Real.exp (-c * (m : ℝ)) := by ext m; congr 3; omega
  have hs := (tsum_exp_neg_mul hc).1
  have hsum : Summable (fun k : ℕ ↦ Real.exp (-c * ((k / 2 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      (fun k ↦ (?_ : _ ≤ Real.exp (c / 2) * Real.exp (-(c / 2) * (k : ℝ))))
      ((tsum_exp_neg_mul (half_pos hc)).1.mul_left _)
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hr : (k : ℝ) ≤ ((2 * (k / 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
    push_cast at hr; nlinarith
  exact ⟨hsum, by rw [← tsum_even_add_odd (h1 ▸ hs) (h2 ▸ hs), h1, h2,
    (tsum_exp_neg_mul hc).2]; ring⟩

private lemma sum_Ico_exp_neg_mul_le {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    (∑ s ∈ Finset.Ico a b, Real.exp (-c * (s : ℝ))) ≤
      Real.exp (-c * (a : ℝ)) / (1 - Real.exp (-c)) := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    have : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)); positivity
  · have hbij : (∑ s ∈ Finset.Ico a b, Real.exp (-c * (s : ℝ))) =
        Real.exp (-c * (a : ℝ)) * ∑ j ∈ Finset.range (b - a), Real.exp (-c * (j : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun s _ ↦ s - a)
        (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ _ ↦ by
          have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
        (fun j hj ↦ ⟨a + j, Finset.mem_Ico.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun s hs ↦ by rw [← Real.exp_add, Nat.cast_sub (Finset.mem_Ico.mp hs).1]; congr 1; ring)
    rw [hbij, div_eq_mul_one_div, ← (tsum_exp_neg_mul hc).2]
    exact mul_le_mul_of_nonneg_left
      ((tsum_exp_neg_mul hc).1.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le

private lemma exp_shifted_tsum {c : ℝ} (hc : 0 < c) (K : ℕ) :
    Summable (fun m : ℕ ↦ Real.exp (-c * ((K + m : ℕ) : ℝ))) ∧
      (∑' m : ℕ, Real.exp (-c * ((K + m : ℕ) : ℝ))) =
        Real.exp (-c * (K : ℝ)) / (1 - Real.exp (-c)) := by
  rw [show (fun m : ℕ ↦ Real.exp (-c * ((K + m : ℕ) : ℝ))) =
      fun m : ℕ ↦ Real.exp (-c * (K : ℝ)) * Real.exp (-c * (m : ℝ)) by
    ext m; rw [Nat.cast_add, ← Real.exp_add]; congr 1; ring]
  exact ⟨(tsum_exp_neg_mul hc).1.mul_left _,
    by rw [tsum_mul_left, (tsum_exp_neg_mul hc).2, mul_one_div]⟩

end Preliminaries

section PathwiseDecomposition

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [MeasurableSpace X]

/-- Adequate-exploitation coin event on `[ν - 1 + k / 2, ν - 1 + k)`: at least half of the
expected `(k - k / 2) * (1 - ε)` exploitation rounds occur. -/
def goodCoinEvent (G : EpsGreedyDetector Θ A X) (ν k : ℕ) : Set (TrajSpace (Bool × A) A X) :=
  {ω | ((k - k / 2 : ℕ) : ℝ) * (1 - G.ε) / 2 ≤
    ∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k), if exploreCoin l ω then (0 : ℝ) else 1}

@[simp]
theorem mem_goodCoinEvent {G : EpsGreedyDetector Θ A X} {ν k : ℕ} {ω : TrajSpace (Bool × A) A X} :
    ω ∈ goodCoinEvent G ν k ↔
      ((k - k / 2 : ℕ) : ℝ) * (1 - G.ε) / 2 ≤
        ∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k),
          if exploreCoin l ω then (0 : ℝ) else 1 := Iff.rfl

private lemma measurable_exploreCoin' (l : ℕ) : Measurable (exploreCoin (A := A) (X := X) l) :=
  (funext (exploreCoin_def l)) ▸ measurable_fst.comp (measurable_randAt (A := A) l)

theorem measurableSet_goodCoinEvent (G : EpsGreedyDetector Θ A X) (ν k : ℕ) :
    MeasurableSet (goodCoinEvent (X := X) G ν k) :=
  measurableSet_le measurable_const (Finset.measurable_sum _ fun l _ ↦ Measurable.ite
    ((measurable_exploreCoin' (A := A) (X := X) l) (measurableSet_singleton true))
    measurable_const measurable_const)

/-- Bad exploitation likelihood-ratio event on `[ν - 1 + k / 2, ν - 1 + k)`: `goodCoinEvent`
holds, while the exploitation log-likelihood-ratio sum at `G.optAction θStar` is `< log β`. -/
def badExploitEvent (Pobs : Θ → A → Measure X) (θ₀ : Θ) (G : EpsGreedyDetector Θ A X)
    (θStar : Θ) (ν k : ℕ) : Set (TrajSpace (Bool × A) A X) :=
  {ω | (∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k),
      if exploreCoin l ω then (0 : ℝ)
      else llr (Pobs θStar (G.optAction θStar)) (Pobs θ₀ (G.optAction θStar))
        (armObsAt l ω (G.optAction θStar))) < Real.log G.β} ∩ goodCoinEvent G ν k

@[simp]
theorem mem_badExploitEvent {Pobs : Θ → A → Measure X} {θ₀ : Θ}
    {G : EpsGreedyDetector Θ A X} {θStar : Θ} {ν k : ℕ} {ω : TrajSpace (Bool × A) A X} :
    ω ∈ badExploitEvent Pobs θ₀ G θStar ν k ↔
      (∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k),
        if exploreCoin l ω then (0 : ℝ)
        else llr (Pobs θStar (G.optAction θStar)) (Pobs θ₀ (G.optAction θStar))
          (armObsAt l ω (G.optAction θStar))) < Real.log G.β ∧
        ω ∈ goodCoinEvent G ν k := Iff.rfl

theorem measurableSet_badExploitEvent (Pobs : Θ → A → Measure X) (θ₀ : Θ)
    (G : EpsGreedyDetector Θ A X) (θStar : Θ) (ν k : ℕ) :
    MeasurableSet (badExploitEvent Pobs θ₀ G θStar ν k) :=
  (measurableSet_lt (Finset.measurable_sum _ fun l _ ↦ Measurable.ite
    ((measurable_exploreCoin' (A := A) (X := X) l) (measurableSet_singleton true)) measurable_const
    ((measurable_llr _ _).comp ((measurable_pi_apply _).comp (measurable_armObsAt (A := A) l))))
    measurable_const).inter (measurableSet_goodCoinEvent G ν k)

private lemma lt_excessDelay_iff_lt_stoppedSteps {V : Type u} [MeasurableSpace V]
    (D : BanditChangeDetector V A X) {ν k : ℕ} (hν : 1 ≤ ν) {ω : TrajSpace V A X} :
    (k : WithTop ℕ) < excessDelay D ν ω ↔ ((ν - 1 + k : ℕ) : WithTop ℕ) < stoppedSteps D ω := by
  rw [excessDelay_def, stoppingTime_def]
  rcases eq_or_ne (stoppedSteps D ω) ⊤ with htop | hne
  · rw [htop, WithTop.top_add, show (⊤ : WithTop ℕ) - ↑ν = ⊤ from WithTop.top_sub_coe]; simp
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hs, ← WithTop.coe_one, ← WithTop.coe_add, Nat.cast_withTop, Nat.cast_withTop,
      ← WithTop.coe_sub, Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_lt_coe]; omega

/-- Pathwise reduction of `{ω | (k : WithTop ℕ) < excessDelay G.toDetector ν ω}` into the union of
the post-change bad exploration event over `[k / 2, k)`, `(goodCoinEvent G ν k)ᶜ`, and
`badExploitEvent Pobs θ₀ G θStar ν k`. -/
theorem excessDelay_gt_subset_badEvents [Countable A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (G : EpsGreedyDetector Θ A X)
    {θStar : Θ} (hStar : θStar ∈ G.Θ₁)
    (hobsStar : ∀ x a, G.obsFun θStar x a = llr (Pobs θStar a) (Pobs θ₀ a) x)
    {ν : ℕ} (hν : 1 ≤ ν) (k : ℕ) :
    {ω | (k : WithTop ℕ) < excessDelay G.toDetector ν ω} ⊆
      (⋃ s ∈ Finset.Ico (k / 2) k, exploreBadEvent G θStar (ν - 1 + s)) ∪
        (goodCoinEvent G ν k)ᶜ ∪ badExploitEvent Pobs θ₀ G θStar ν k := by
  intro ω hω
  have hnot_ge : ¬ Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (fun θ ↦ exploitQueue G θ (ν - 1 + k) ω) := by
    rw [← stopDecision_epsGreedy_iff]
    simp [stopDecision_of_lt_stoppedSteps
      ((lt_excessDelay_iff_lt_stoppedSteps G.toDetector hν).mp hω)]
  have hsum_lt : (∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k),
      exploitIncrement G θStar l ω) < Real.log G.β := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt
      (Finset.le_sup' (fun θ ↦ exploitQueue G θ (ν - 1 + k) ω) hStar) (lt_of_not_ge hnot_ge))
    rw [exploitQueue_eq_sup'_sum_Ico]
    exact Finset.le_sup' (fun i ↦ ∑ j ∈ Finset.Ico i (ν - 1 + k), exploitIncrement G θStar j ω)
      (Finset.mem_range.mpr (by omega))
  by_cases hB : ω ∈ ⋃ s ∈ Finset.Ico (k / 2) k, exploreBadEvent G θStar (ν - 1 + s)
  · exact Or.inl (Or.inl hB)
  · by_cases hC : ω ∈ goodCoinEvent G ν k
    · refine Or.inr ⟨?_, hC⟩
      suffices heq : (∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k), if exploreCoin l ω then (0 : ℝ)
          else llr (Pobs θStar (G.optAction θStar)) (Pobs θ₀ (G.optAction θStar))
            (armObsAt l ω (G.optAction θStar))) =
          ∑ l ∈ Finset.Ico (ν - 1 + k / 2) (ν - 1 + k), exploitIncrement G θStar l ω by
        change _ < Real.log G.β; rwa [heq]
      refine Finset.sum_congr rfl fun l hl ↦ ?_; obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.mp hl
      cases hcoin : exploreCoin l ω with
      | true => simp [exploitIncrement_def, hcoin]
      | false =>
          have hnotB_l : ω ∉ exploreBadEvent G θStar l := fun hmem ↦ hB <| Set.mem_iUnion₂.mpr
            ⟨l - (ν - 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              by rwa [show ν - 1 + (l - (ν - 1)) = l by omega]⟩
          simp [exploitIncrement_def, hcoin, obsAt_def,
            actionAt_eq_optAction_of_notMem_exploreBadEvent G hStar hnotB_l hcoin, hobsStar]
    · exact Or.inl (Or.inr hC)

end PathwiseDecomposition

section CoinConcentration

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A] [MeasurableSpace X]
  {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]

/-- Hoeffding upper bound on `(goodCoinEvent G ν k)ᶜ` under `changeMeasure`:
$\mathbb{P}^{(\nu, \theta^*)}[(G_{\nu + k / 2, \nu + k})^c] \le
\exp(- (k - \lfloor k / 2 \rfloor)(1 - \epsilon)^2 / 2)$. -/
theorem measureReal_compl_goodCoinEvent_le (G : EpsGreedyDetector Θ A X)
    (θ₀ θStar : Θ) (ν k : ℕ) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real (goodCoinEvent G ν k)ᶜ ≤
      Real.exp (-((k - k / 2 : ℕ) : ℝ) * (1 - G.ε) ^ 2 / 2) := by
  rcases eq_or_ne (k - k / 2) 0 with hL0 | hLpos
  · rw [hL0, Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  · let μν := changeMeasure Pobs θ₀ G.toDetector ν θStar
    let Ik := Finset.Ico (ν - 1 + k / 2) (ν - 1 + k)
    have hcard : Ik.card = k - k / 2 := by rw [Nat.card_Ico]; omega
    let W : ℕ → TrajSpace (Bool × A) A X → ℝ :=
      fun l ω ↦ (if exploreCoin l ω then (1 : ℝ) else 0) - G.ε
    have hW_indep : iIndepFun W μν := by
      dsimp only [μν]; rw [changeMeasure_def]
      let φ : Bool × A → ℝ := fun p ↦ (if p.1 then (1 : ℝ) else 0) - G.ε
      have hφ : Measurable φ := (Measurable.ite (measurable_fst (measurableSet_singleton true))
        measurable_const measurable_const).sub measurable_const
      rw [show W = fun l ↦ φ ∘ fun ω ↦ ω (Sum.inl l) by
        ext l ω; change (if (randAt l ω).1 = true then 1 else 0) - G.ε = _; rw [randAt_def]; rfl]
      exact ((iIndepFun_coord_infinitePi Pobs G.toDetector _).precomp Sum.inl_injective).comp
        (fun _ ↦ φ) (fun _ ↦ hφ)
    have hW_subG : ∀ l ∈ Ik, HasSubgaussianMGF (W l) (1 / 4 : ℝ≥0) μν := fun l _ ↦ by
      let B : TrajSpace (Bool × A) A X → ℝ := fun ω ↦ if exploreCoin l ω then 1 else 0
      have hB_meas : Measurable B := Measurable.ite
        ((measurable_exploreCoin' (A := A) (X := X) l) (measurableSet_singleton true))
        measurable_const measurable_const
      have hB_mean : ∫ ω, B ω ∂μν = G.ε := by
        let φ : Bool × A → ℝ := fun p ↦ if p.1 then 1 else 0
        have hφ : Measurable φ := Measurable.ite (measurable_fst (measurableSet_singleton true))
          measurable_const measurable_const
        dsimp only [μν]; rw [changeMeasure_def, show ∫ ω, B ω ∂_ = ∫ ω, φ (randAt l ω) ∂_ from
            integral_congr_ae (ae_of_all _ fun ω ↦ by simp [B, φ, exploreCoin_def]),
          ← integral_map (measurable_randAt l).aemeasurable hφ.aestronglyMeasurable,
          map_randAt_infinitePi, EpsGreedyDetector.toDetector_randLaw,
          integral_prod _ Integrable.of_finite, EpsGreedyDetector.coinLaw_def,
          integral_bernoulliMeasure]; simp [φ]
      have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μν) (a := (0 : ℝ)) (b := 1)
        hB_meas.aemeasurable
        (ae_of_all _ fun ω ↦ by dsimp [B]; split_ifs <;> constructor <;> norm_num)
      rw [hB_mean] at hsub
      rwa [show ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) by ext; push_cast; norm_num]
        at hsub
    let u : ℝ := ((k - k / 2 : ℕ) : ℝ) * (1 - G.ε) / 2
    have hu0 : 0 ≤ u :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr G.hε1)) (by norm_num)
    have hsub : (goodCoinEvent (X := X) G ν k)ᶜ ⊆ {ω | u ≤ ∑ l ∈ Ik, W l ω} := by
      intro ω hω
      simp only [Set.mem_compl_iff, mem_goodCoinEvent, not_le, Set.mem_ofPred_eq] at hω ⊢
      have hsum_eq : (∑ l ∈ Ik, W l ω) = ((k - k / 2 : ℕ) : ℝ) * (1 - G.ε) -
          ∑ l ∈ Ik, (if exploreCoin l ω then (0 : ℝ) else 1) := by
        simp_rw [show ∀ l, W l ω = (1 - G.ε) - (if exploreCoin l ω then (0 : ℝ) else 1) from
          fun l ↦ by dsimp [W]; split_ifs <;> ring,
          Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]; ring
      rw [hsum_eq]; dsimp [u]; linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep hW_subG hu0).trans_eq ?_)
    have : (0 : ℝ) < ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hLpos
    congr 1; simp only [Finset.sum_const, hcard, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, u]; field_simp; ring

/-- Simplified Hoeffding bound $\mathbb{P}^{(\nu, \theta^*)}[(G_{\nu + k / 2, \nu + k})^c] \le
\exp(- k (1 - \epsilon)^2 / 4)$ valid for all $\epsilon \in [0, 1]$. -/
theorem measureReal_compl_goodCoinEvent_le_exp_div_four (G : EpsGreedyDetector Θ A X)
    (θ₀ θStar : Θ) (ν k : ℕ) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real (goodCoinEvent G ν k)ᶜ ≤
      Real.exp (-(k : ℝ) * (1 - G.ε) ^ 2 / 4) := by
  refine (measureReal_compl_goodCoinEvent_le G θ₀ θStar ν k).trans (Real.exp_le_exp.mpr ?_)
  have hr : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * (k - k / 2))
  nlinarith [sq_nonneg (1 - G.ε)]

/-- Specialization of `measureReal_compl_goodCoinEvent_le_exp_div_four` to $\epsilon \le 1 / 2$:
$\mathbb{P}^{(\nu, \theta^*)}[(G_{\nu + k / 2, \nu + k})^c] \le \exp(-k / 16)$. -/
theorem measureReal_compl_goodCoinEvent_le_exp_div_sixteen (G : EpsGreedyDetector Θ A X)
    (hε : G.ε ≤ 1 / 2) (θ₀ θStar : Θ) (ν k : ℕ) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real (goodCoinEvent G ν k)ᶜ ≤
      Real.exp (-(k : ℝ) / 16) := by
  refine (measureReal_compl_goodCoinEvent_le_exp_div_four G θ₀ θStar ν k).trans
    (Real.exp_le_exp.mpr ?_)
  have h1 : (1 / 4 : ℝ) ≤ (1 - G.ε) ^ 2 := by nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end CoinConcentration

section ExploitConcentration

private lemma coinSubsetEvent_eq {A X : Type u} (Ik J : Finset ℕ) :
    {ω : TrajSpace (Bool × A) A X | Ik.filter (fun l ↦ !exploreCoin l ω) = J} =
      if J ⊆ Ik then ⋂ l ∈ Ik, {ω | exploreCoin l ω = !decide (l ∈ J)} else ∅ := by
  split_ifs with hsub
  · ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
    refine ⟨fun h l hl ↦ ?_, fun h l ↦ ?_⟩
    · have hlJ := h l; cases hc : exploreCoin l ω <;> by_cases hm : l ∈ J <;>
        simp [hc, hm, hl] at hlJ ⊢
    · by_cases hl : l ∈ Ik
      · have hc := h l hl; by_cases hm : l ∈ J <;> simp [hl, hm, hc]
      · have hm : l ∉ J := fun hJ ↦ hl (hsub hJ); simp [hl, hm]
  · ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ hsub (h ▸ Finset.filter_subset _ _)

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A] [MeasurableSpace X]
  {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]

/-- Sub-Gaussian Chernoff upper bound on `badExploitEvent Pobs θ₀ G θStar ν k` under
`changeMeasure`, proved by partitioning over the subset of exploitation rounds and decoupling
exploration coins (`Sum.inl`) from arm observations (`Sum.inr`). -/
theorem measureReal_badExploitEvent_le (G : EpsGreedyDetector Θ A X)
    {θ₀ θStar : Θ} {r : ℝ} (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hStar : θStar ∈ G.Θ₁) (hε1 : G.ε < 1) {ν k : ℕ} (hν : 1 ≤ ν) (hk : 1 ≤ k)
    (hμ_pos : 0 < marginalKLReal Pobs θStar θ₀ (G.optAction θStar))
    (hk_ge : 4 * Real.log G.β /
      ((1 - G.ε) * marginalKLReal Pobs θStar θ₀ (G.optAction θStar)) ≤ (k : ℝ)) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real (badExploitEvent Pobs θ₀ G θStar ν k) ≤
      Real.exp (-((k : ℝ) * (1 - G.ε) * marginalKLReal Pobs θStar θ₀ (G.optAction θStar) / 4 -
          Real.log G.β) ^ 2 / ((k : ℝ) * (1 - G.ε) * r / 2)) := by
  let μν := changeMeasure Pobs θ₀ G.toDetector ν θStar
  let aStar := G.optAction θStar; let μStar := marginalKLReal Pobs θStar θ₀ aStar
  let Ik := Finset.Ico (ν - 1 + k / 2) (ν - 1 + k); let jStar : ℝ := (k : ℝ) * (1 - G.ε) / 4
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have h1ε : 0 < 1 - G.ε := sub_pos.mpr hε1; have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hjStar_pos : 0 < jStar := by dsimp [jStar]; positivity
  have hlog0 : 0 ≤ Real.log G.β := Real.log_nonneg G.hβ
  have hLj : Real.log G.β ≤ jStar * μStar := by
    have h1 := (div_le_iff₀ (mul_pos h1ε hμ_pos)).mp hk_ge; dsimp [jStar]; linarith
  let Z : ℕ → TrajSpace (Bool × A) A X → ℝ :=
    fun l ω ↦ llr (Pobs θStar aStar) (Pobs θ₀ aStar) (armObsAt l ω aStar)
  let V : ℕ → TrajSpace (Bool × A) A X → ℝ := fun l ω ↦ if ν - 1 ≤ l then μStar - Z l ω else 0
  have hV_indep : iIndepFun V μν := by
    dsimp only [μν]; rw [changeMeasure_def]
    let ψ : ℕ → (A → X) → ℝ := fun l y ↦
      if ν - 1 ≤ l then μStar - llr (Pobs θStar aStar) (Pobs θ₀ aStar) (y aStar) else 0
    rw [show V = fun l ↦ ψ l ∘ fun ω ↦ ω (Sum.inr l) by
      ext l ω; dsimp [V, ψ, Z]; rw [armObsAt_def]; rfl]
    refine ((iIndepFun_coord_infinitePi Pobs G.toDetector _).precomp Sum.inr_injective).comp ψ
      fun l ↦ ?_
    dsimp [ψ]; split_ifs
    · exact measurable_const.sub ((measurable_llr _ _).comp (measurable_pi_apply aStar))
    · exact measurable_const
  have hV_subG : ∀ l ∈ Ik, HasSubgaussianMGF (V l) (Real.toNNReal r) μν := fun l hl ↦ by
    have hl_ge : ν - 1 ≤ l := by have := (Finset.mem_Ico.mp hl).1; omega
    have hStar_mem : θStar ∈ insert θ₀ (G.Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hStar
    have h0_mem : θ₀ ∈ insert θ₀ (G.Θ₁ : Set Θ) := Set.mem_insert θ₀ _
    have hsg :=
      ((hasSubgaussianLLR_iff.mp hLLR).2.2 θStar hStar_mem θStar hStar_mem θ₀ h0_mem aStar).neg
    rw [hLLR.integral_llr_eq_marginalKLReal hStar_mem h0_mem aStar] at hsg
    have hmap : μν.map (fun ω ↦ armObsAt l ω aStar) = Pobs θStar aStar := by
      dsimp only [μν]; rw [changeMeasure_def, map_armObsAt_eval_infinitePi,
        changeParam_of_ge (by omega)]
    rw [show V l = (fun x ↦ -(llr (Pobs θStar aStar) (Pobs θ₀ aStar) x - μStar)) ∘
        fun ω ↦ armObsAt l ω aStar by
      ext ω; dsimp [V, Z, μStar]; simp only [hl_ge, ↓reduceIte]; ring]
    refine HasSubgaussianMGF.of_map
      ((measurable_pi_apply aStar).comp (measurable_armObsAt l)).aemeasurable ?_
    rw [hmap]; exact hsg.congr (ae_of_all _ fun _ ↦ rfl)
  let 𝒜 := Ik.powerset.filter (fun J ↦ jStar ≤ (J.card : ℝ))
  let CoinEv : Finset ℕ → Set (TrajSpace (Bool × A) A X) :=
    fun J ↦ {ω | Ik.filter (fun l ↦ !exploreCoin l ω) = J}
  let ObsEv : Finset ℕ → Set (TrajSpace (Bool × A) A X) :=
    fun J ↦ {ω | (∑ l ∈ J, Z l ω) < Real.log G.β}
  have hincl : badExploitEvent Pobs θ₀ G θStar ν k ⊆ ⋃ J ∈ 𝒜, (CoinEv J ∩ ObsEv J) := by
    intro ω ⟨hsum, hcoin⟩; let J := Ik.filter (fun l ↦ !exploreCoin l ω)
    have hcard_eq : (J.card : ℝ) = ∑ l ∈ Ik, if exploreCoin l ω then (0 : ℝ) else 1 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by cases exploreCoin l ω <;> simp
    have hjJ : jStar ≤ (J.card : ℝ) := by
      rw [hcard_eq]
      have hr' : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k ≤ 2 * (k - k / 2))
      exact (by dsimp [jStar]; nlinarith :
        jStar ≤ ((k - k / 2 : ℕ) : ℝ) * (1 - G.ε) / 2).trans hcoin
    have hsum_J : (∑ l ∈ J, Z l ω) = ∑ l ∈ Ik, if exploreCoin l ω then (0 : ℝ) else Z l ω := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun l _ ↦ by cases exploreCoin l ω <;> simp
    refine Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hjJ⟩) ⟨rfl, ?_⟩
    change (∑ l ∈ J, Z l ω) < Real.log G.β; rw [hsum_J]; exact hsum
  let Zc : (p : ℕ ⊕ ℕ) → TrajSpace (Bool × A) A X → TrajCoord (Bool × A) A X p := fun p ω ↦ ω p
  have hind_blocks : Indep (TauCeti.Probability.blockSigma Zc (Set.range Sum.inl))
      (TauCeti.Probability.blockSigma Zc (Set.range Sum.inr)) μν := by
    dsimp only [μν]; rw [changeMeasure_def]
    refine TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_coord_infinitePi Pobs G.toDetector _) (fun p ↦ measurable_pi_apply p) ?_
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; cases hj
  let Bexp : ℝ := Real.exp (-((k : ℝ) * (1 - G.ε) * μStar / 4 - Real.log G.β) ^ 2 /
    ((k : ℝ) * (1 - G.ε) * r / 2))
  have hterm : ∀ J ∈ 𝒜, μν.real (CoinEv J ∩ ObsEv J) ≤ μν.real (CoinEv J) * Bexp := by
    intro J hJ; obtain ⟨hJ_sub, hjJ⟩ := Finset.mem_filter.mp hJ; rw [Finset.mem_powerset] at hJ_sub
    have hmc : MeasurableSet[TauCeti.Probability.blockSigma Zc (Set.range Sum.inl)] (CoinEv J) := by
      let _ := TauCeti.Probability.blockSigma Zc (Set.range Sum.inl)
      change MeasurableSet {ω | Ik.filter (fun l ↦ !exploreCoin l ω) = J}
      rw [coinSubsetEvent_eq, ite_eq_left_of_eq_true _ _ (eq_true hJ_sub)]
      refine MeasurableSet.biInter Ik.countable_toSet fun l _ ↦ ?_
      have hm : Measurable (exploreCoin (A := A) (X := X) l) := by
        rw [funext (exploreCoin_def l), funext (randAt_def l)]
        exact measurable_fst.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zc) ⟨l, rfl⟩)
      exact hm (measurableSet_singleton _)
    have hmo : MeasurableSet[TauCeti.Probability.blockSigma Zc (Set.range Sum.inr)] (ObsEv J) := by
      let _ := TauCeti.Probability.blockSigma Zc (Set.range Sum.inr)
      refine measurableSet_lt (Finset.measurable_sum J fun l _ ↦ ?_) measurable_const
      have harm : Measurable (armObsAt (V := Bool × A) (A := A) (X := X) l) := by
        rw [funext (armObsAt_def l)]
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zc) ⟨l, rfl⟩
      exact (measurable_llr _ _).comp ((measurable_pi_apply aStar).comp harm)
    have hinter_eq : μν (CoinEv J ∩ ObsEv J) = μν (CoinEv J) * μν (ObsEv J) :=
      (Indep_iff _ _ _).mp hind_blocks _ _ hmc hmo
    rw [measureReal_def, hinter_eq, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hObs_sub : ObsEv J ⊆ {ω | (J.card : ℝ) * μStar - Real.log G.β ≤ ∑ l ∈ J, V l ω} := by
      intro ω hω; simp only [ObsEv, Set.mem_ofPred_eq] at hω ⊢
      have hV_sum : (∑ l ∈ J, V l ω) = (J.card : ℝ) * μStar - ∑ l ∈ J, Z l ω := by
        have hpt : ∀ l ∈ J, V l ω = μStar - Z l ω := fun l hl ↦ by
          have hl1 : ν - 1 ≤ l := by have := (Finset.mem_Ico.mp (hJ_sub hl)).1; omega
          dsimp [V]; simp [hl1]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hV_sum]; linarith
    have huJ : 0 ≤ (J.card : ℝ) * μStar - Real.log G.β := by
      linarith [mul_le_mul_of_nonneg_right hjJ hμ_pos.le]
    refine ((measureReal_mono hObs_sub (measure_ne_top _ _)).trans
      (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hV_indep
        (fun l hl ↦ hV_subG l (hJ_sub hl)) huJ)).trans (Real.exp_le_exp.mpr ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal r hr.le]
    rw [show -((J.card : ℝ) * μStar - Real.log G.β) ^ 2 / (2 * ((J.card : ℝ) * r)) =
        -((J.card : ℝ) * μStar - Real.log G.β) ^ 2 / (2 * (J.card : ℝ) * r) by ring,
      show -((k : ℝ) * (1 - G.ε) * μStar / 4 - Real.log G.β) ^ 2 /
        ((k : ℝ) * (1 - G.ε) * r / 2) = -(jStar * μStar - Real.log G.β) ^ 2 / (2 * jStar * r) by
        dsimp [jStar]; ring, neg_div, neg_div, neg_le_neg_iff]
    exact chernoff_exponent_mono hjStar_pos hjJ hμ_pos hr hlog0 hLj
  have hsum_coin : (∑ J ∈ 𝒜, μν.real (CoinEv J)) ≤ 1 := by
    have hdisj : (𝒜 : Set (Finset ℕ)).PairwiseDisjoint CoinEv :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hmeas : ∀ J ∈ 𝒜, MeasurableSet (CoinEv J) := fun J _ ↦ by
      change MeasurableSet {ω : TrajSpace (Bool × A) A X | Ik.filter (fun l ↦ !exploreCoin l ω) = J}
      rw [coinSubsetEvent_eq]; split_ifs
      · exact MeasurableSet.biInter Ik.countable_toSet fun l _ ↦
          (measurable_exploreCoin' (A := A) (X := X) l) (measurableSet_singleton _)
      · exact MeasurableSet.empty
    rw [← measureReal_biUnion_finset hdisj hmeas]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  calc μν.real (badExploitEvent Pobs θ₀ G θStar ν k)
      ≤ μν.real (⋃ J ∈ 𝒜, (CoinEv J ∩ ObsEv J)) := measureReal_mono hincl (measure_ne_top _ _)
    _ ≤ ∑ J ∈ 𝒜, μν.real (CoinEv J ∩ ObsEv J) := measureReal_biUnion_finset_le 𝒜 _
    _ ≤ ∑ J ∈ 𝒜, μν.real (CoinEv J) * Bexp := Finset.sum_le_sum hterm
    _ = (∑ J ∈ 𝒜, μν.real (CoinEv J)) * Bexp := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * Bexp := mul_le_mul_of_nonneg_right hsum_coin (Real.exp_pos _).le
    _ = Bexp := one_mul _

end ExploitConcentration

section TailSummation

private lemma toENNReal_eq_tsum_indicator {Ω : Type*} (T : Ω → WithTop ℕ) (ω : Ω) :
    ENat.toENNReal (T ω) =
      ∑' k : ℕ, {ω' : Ω | (k : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  rcases eq_or_ne (T ω) ⊤ with htop | hne
  · rw [htop]; simp_rw [show ∀ k : ℕ, {ω' : Ω | (k : WithTop ℕ) < T ω'}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 from fun k ↦
      Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, htop]; exact WithTop.coe_lt_top k) _]
    exact (by simp : ENat.toENNReal ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞))
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [show ENat.toENNReal (T ω) = (n : ℝ≥0∞) by rw [← hn]; exact ENat.toENNReal_coe n,
      tsum_eq_sum (s := Finset.range n)]
    · rw [Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, ← hn]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk)) _,
        Finset.sum_const, Finset.card_range, nsmul_one]
    · intro k hk; rw [Finset.mem_range, not_lt] at hk
      exact Set.indicator_of_notMem
        (by rw [Set.mem_ofPred_eq, ← hn, not_lt]; exact WithTop.coe_le_coe.mpr hk) _

private lemma measurableSet_lt_excessDelay {V A X : Type u} [MeasurableSpace V]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (D : BanditChangeDetector V A X) {ν : ℕ} (hν : 1 ≤ ν) (k : ℕ) :
    MeasurableSet {ω : TrajSpace V A X | (k : WithTop ℕ) < excessDelay D ν ω} := by
  rw [show {ω : TrajSpace V A X | (k : WithTop ℕ) < excessDelay D ν ω} =
      {ω | stoppedSteps D ω ≤ ((ν - 1 + k : ℕ) : WithTop ℕ)}ᶜ by
    ext ω; simp [lt_excessDelay_iff_lt_stoppedSteps D hν]]
  exact ((trajFiltration D).le (ν - 1 + k) _ (isStoppingTime_stoppedSteps D (ν - 1 + k))).compl

private lemma measurable_excessDelay {V A X : Type u} [MeasurableSpace V]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (D : BanditChangeDetector V A X) (ν : ℕ) : Measurable (excessDelay D ν) := by
  rw [show excessDelay D ν = (fun s : WithTop ℕ ↦ s + 1 - (ν : WithTop ℕ)) ∘ stoppedSteps D by
    ext ω; rw [Function.comp_apply, excessDelay_def, stoppingTime_def]]
  exact (measurable_of_countable _).comp (isStoppingTime_stoppedSteps D).measurable'

/-- When `stoppingTime D` is almost surely finite and `(excessDelay D ν ·).untopA` is integrable,
the `ℝ≥0∞` Lebesgue integral of `ENat.toENNReal (excessDelay D ν ·)` equals `ENNReal.ofReal` of
the Bochner expectation of `(excessDelay D ν ·).untopA`. -/
theorem lintegral_toENNReal_excessDelay_eq_ofReal_integral {V A X : Type u}
    [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X]
    {D : BanditChangeDetector V A X} {ν : ℕ} {μ : Measure (TrajSpace V A X)}
    (hfin : μ {ω | stoppingTime D ω = ⊤} = 0)
    (hint : Integrable (fun ω ↦ ((excessDelay D ν ω).untopA : ℝ)) μ) :
    (∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂μ) =
      ENNReal.ofReal (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  have hae : ∀ᵐ ω ∂μ, stoppingTime D ω ≠ ⊤ := ae_iff.mpr (by simpa only [ne_eq, not_not] using hfin)
  refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_); dsimp only
  have hex_ne : excessDelay D ν ω ≠ ⊤ := by
    rw [excessDelay_def]; obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
    rw [← ht, Nat.cast_withTop, ← WithTop.coe_sub]; simp
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hex_ne
  rw [← hk]; exact (ENat.toENNReal_coe k).trans (ENNReal.ofReal_natCast k).symm

/-- Real-valued corollary of `lintegral_toENNReal_excessDelay_eq_ofReal_integral`. -/
theorem toReal_lintegral_toENNReal_excessDelay_eq_integral {V A X : Type u}
    [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X]
    {D : BanditChangeDetector V A X} {ν : ℕ} {μ : Measure (TrajSpace V A X)}
    (hfin : μ {ω | stoppingTime D ω = ⊤} = 0)
    (hint : Integrable (fun ω ↦ ((excessDelay D ν ω).untopA : ℝ)) μ) :
    (∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂μ).toReal =
      ∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂μ := by
  rw [lintegral_toENNReal_excessDelay_eq_ofReal_integral hfin hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

private lemma tsum_measureReal_nat_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hY_int : Integrable Y μ) :
    Summable (fun m : ℕ ↦ μ.real {ω | (m : ℝ) < Y ω}) ∧
      (∑' m : ℕ, μ.real {ω | (m : ℝ) < Y ω}) ≤ μ.real {ω | 0 < Y ω} + ∫ ω, Y ω ∂μ := by
  let S : ℕ → Set Ω := fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) < Y ω}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_lt measurable_const hY_meas
  have hpt : ∀ ω, (∑' n : ℕ, (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ≤ ENNReal.ofReal (Y ω) := by
    intro ω; rw [tsum_eq_sum (s := Finset.range ⌊Y ω⌋₊) fun n hn ↦ Set.indicator_of_notMem (by
      rw [Finset.mem_range, not_lt] at hn; simp only [S, Set.mem_ofPred_eq, not_lt]
      exact (Nat.lt_floor_add_one (Y ω)).le.trans (by exact_mod_cast Nat.succ_le_succ hn)) _]
    exact ((Finset.sum_le_sum fun n _ ↦ Set.indicator_le_self _ _ ω).trans_eq (by simp)).trans
      (ENNReal.ofReal_le_ofReal (Nat.floor_le (hY_nn ω)))
  have hlint : (∑' n : ℕ, ENNReal.ofReal (μ.real (S n))) ≤ ENNReal.ofReal (∫ ω, Y ω ∂μ) := by
    rw [show (∑' n : ℕ, ENNReal.ofReal (μ.real (S n))) =
        ∫⁻ ω, (∑' n : ℕ, (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂μ by
      rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hS_meas n)).aemeasurable]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_indicator_const (hS_meas n), one_mul, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)],
      ofReal_integral_eq_lintegral_ofReal hY_int (ae_of_all _ hY_nn)]
    exact lintegral_mono hpt
  have hsum_succ : Summable (fun n : ℕ ↦ μ.real (S n)) := ENNReal.summable_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (by simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hlint))
  have hle_succ : (∑' n : ℕ, μ.real (S n)) ≤ ∫ ω, Y ω ∂μ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_succ] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hY_nn)).mp hlint
  have hsum_all : Summable (fun m : ℕ ↦ μ.real {ω | (m : ℝ) < Y ω}) :=
    (summable_nat_add_iff 1).mp hsum_succ
  have hsplit := hsum_all.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero] at hsplit; exact ⟨hsum_all, by linarith⟩

private lemma lintegral_tail_le_of_pointwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → WithTop ℕ}
    (hT : ∀ k : ℕ, MeasurableSet {ω | (k : WithTop ℕ) < T ω})
    {K : ℕ} {b : ℕ → ℝ} (hb_nn : ∀ m, 0 ≤ b m) (hb_sum : Summable b)
    (hpt : ∀ m : ℕ, μ.real {ω | ((K + m : ℕ) : WithTop ℕ) < T ω} ≤ b m) :
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤ ENNReal.ofReal ((K : ℝ) + ∑' m : ℕ, b m) := by
  let f : ℕ → ℝ := fun k ↦ if k < K then 1 else b (k - K)
  have hf_shift : (fun m : ℕ ↦ f (m + K)) = b := by ext m; simp [f, show ¬(m + K < K) by omega]
  have hf_sum : Summable f := by rwa [← summable_nat_add_iff K, hf_shift]
  have hlint : (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) =
      ∑' k : ℕ, ENNReal.ofReal (μ.real {ω | (k : WithTop ℕ) < T ω}) := by
    simp_rw [toENNReal_eq_tsum_indicator T]
    rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hT k)).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_indicator_const (hT k), one_mul, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hlint]
  refine (_root_.tsum_le_tsum (g := fun k ↦ ENNReal.ofReal (f k)) fun k ↦
    ENNReal.ofReal_le_ofReal (by
      dsimp only [f]; split_ifs with hlt
      · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
      · simpa only [Nat.add_sub_of_le (not_lt.mp hlt)] using hpt (k - K))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
    dsimp only [f]; split_ifs <;> [exact zero_le_one; exact hb_nn _]) hf_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : (∑ k ∈ Finset.range K, f k) = (K : ℝ) := by
    calc ∑ k ∈ Finset.range K, f k
        = ∑ _ ∈ Finset.range K, (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [f, Finset.mem_range.mp hk]
      _ = (K : ℝ) := by simp
  rw [← hf_sum.sum_add_tsum_nat_add K, hf_shift, hp]

private lemma integral_clamped_window_le {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (G : EpsGreedyDetector Θ A X) {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] {θ₀ θStar θ : Θ} {Dmax r : ℝ}
    (hθ : θ ∈ G.Θ₁) (hε0 : 0 < G.ε) (hΔ : 0 < paramGap Pobs G.π θ₀ θStar θ)
    (hγ : 0 < r + 2 * Dmax ^ 2) (ν M m : ℕ) (hk : 2 ≤ 2 * M + m) :
    (∫ ω, min 1 (∑ s ∈ Finset.Ico ((2 * M + m) / 2) (2 * M + m),
        if exploreQueue G θ (ν - 1) ω < G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ then
          Real.exp (-(G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ -
            exploreQueue G θ (ν - 1) ω) ^ 2 / (2 * (s : ℝ) * (r + 2 * Dmax ^ 2)))
        else 1) ∂(noChangeMeasure Pobs θ₀ G.toDetector)) ≤
      (noChangeMeasure Pobs θ₀ G.toDetector).real
          {ω | ((2 * M + m - 2 : ℕ) : ℝ) <
            4 * exploreQueue G θ (ν - 1) ω / (G.ε * paramGap Pobs G.π θ₀ θStar θ)} +
        (Real.exp (-(G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 / (8 * (r + 2 * Dmax ^ 2))) *
            (M : ℝ)) /
          (1 - Real.exp (-(G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
            (8 * (r + 2 * Dmax ^ 2)))))) *
          Real.exp (-(G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
            (8 * (r + 2 * Dmax ^ 2))) * ((m / 2 : ℕ) : ℝ)) := by
  let μ0 := noChangeMeasure Pobs θ₀ G.toDetector; let k := 2 * M + m
  let Δ := paramGap Pobs G.π θ₀ θStar θ; let γ := r + 2 * Dmax ^ 2
  let c : ℝ := G.ε ^ 2 * Δ ^ 2 / (8 * γ); have hc : 0 < c := by dsimp [c]; positivity
  let Bterm : ℝ → ℕ → ℝ := fun q s ↦
    if q < G.ε * (s : ℝ) * Δ then Real.exp (-(G.ε * (s : ℝ) * Δ - q) ^ 2 / (2 * (s : ℝ) * γ))
    else 1
  have hq_meas := measurable_exploreQueue G hθ (ν - 1)
  have hB_meas : Measurable (fun ω ↦
      min 1 (∑ s ∈ Finset.Ico (k / 2) k, Bterm (exploreQueue G θ (ν - 1) ω) s)) :=
    measurable_const.min (Finset.measurable_sum _ fun s _ ↦ Measurable.ite
      (measurableSet_lt hq_meas measurable_const)
      (Real.measurable_exp.comp (((measurable_const.sub hq_meas).pow_const 2).neg.div_const _))
      measurable_const)
  have hB_int : Integrable (fun ω ↦
      min 1 (∑ s ∈ Finset.Ico (k / 2) k, Bterm (exploreQueue G θ (ν - 1) ω) s)) μ0 :=
    Integrable.of_bound hB_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun s _ ↦ by
        dsimp only [Bterm]; split_ifs <;> positivity))]; exact min_le_left 1 _)
  let E_ind : Set (TrajSpace (Bool × A) A X) :=
    {ω | ((k - 2 : ℕ) : ℝ) < 4 * exploreQueue G θ (ν - 1) ω / (G.ε * Δ)}
  have hE_meas : MeasurableSet E_ind :=
    measurableSet_lt measurable_const ((measurable_const.mul hq_meas).div_const _)
  let cTail : ℝ :=
    (Real.exp (-c * (M : ℝ)) / (1 - Real.exp (-c))) * Real.exp (-c * ((m / 2 : ℕ) : ℝ))
  have hexp_split : Real.exp (-c * ((k / 2 : ℕ) : ℝ)) =
      Real.exp (-c * (M : ℝ)) * Real.exp (-c * ((m / 2 : ℕ) : ℝ)) := by
    rw [show k / 2 = M + m / 2 from Nat.mul_add_div two_pos M m, Nat.cast_add, ← Real.exp_add]
    congr 1; ring
  let fInd : TrajSpace (Bool × A) A X → ℝ := E_ind.indicator (fun _ ↦ (1 : ℝ))
  refine (integral_mono hB_int (((integrable_const 1).indicator hE_meas).add
      (integrable_const cTail)) fun ω ↦ ?_).trans_eq ?_
  · change min 1 (∑ s ∈ Finset.Ico (k / 2) k, Bterm (exploreQueue G θ (ν - 1) ω) s) ≤
      fInd ω + cTail
    let q := exploreQueue G θ (ν - 1) ω; have hq : 0 ≤ q := exploreQueue_nonneg G θ (ν - 1) ω
    have hpt : min 1 (∑ s ∈ Finset.Ico (k / 2) k, Bterm q s) ≤
        (if ((k - 2 : ℕ) : ℝ) < 4 * q / (G.ε * Δ) then (1 : ℝ) else 0) +
          Real.exp (-c * ((k / 2 : ℕ) : ℝ)) / (1 - Real.exp (-c)) := by
      have hexp_nn : 0 ≤ Real.exp (-c * ((k / 2 : ℕ) : ℝ)) / (1 - Real.exp (-c)) :=
        div_nonneg (Real.exp_pos _).le (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
      split_ifs with hlt
      · linarith [min_le_left 1 (∑ s ∈ Finset.Ico (k / 2) k, Bterm q s)]
      · rw [zero_add]; refine (min_le_right 1 _).trans ?_; rw [not_lt] at hlt
        have hk_div : 2 * q / (G.ε * Δ) < ((k / 2 : ℕ) : ℝ) := by
          have hr : (k : ℝ) ≤ ((2 * (k / 2) + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
          push_cast at hr
          have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by dsimp [k]; omega)]; norm_num
          rw [hcast, show 4 * q / (G.ε * Δ) = 2 * (2 * q / (G.ε * Δ)) by ring] at hlt; linarith
        refine (Finset.sum_le_sum fun s hs ↦ ?_).trans (sum_Ico_exp_neg_mul_le hc (k / 2) k)
        have hs_gt : 2 * q / (G.ε * Δ) < (s : ℝ) :=
          hk_div.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hs).1)
        have hq_lt : q < G.ε * (s : ℝ) * Δ / 2 := by
          have := (div_lt_iff₀ (mul_pos hε0 hΔ)).mp hs_gt; linarith
        dsimp only [Bterm]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith))]
        refine Real.exp_le_exp.mpr ?_
        have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (by positivity) hs_gt
        have hdiv := div_le_div_of_nonneg_right
          (by nlinarith : (G.ε * (s : ℝ) * Δ / 2) ^ 2 ≤ (G.ε * (s : ℝ) * Δ - q) ^ 2)
          (by positivity : 0 ≤ 2 * (s : ℝ) * γ)
        rw [show -c * (s : ℝ) = -(G.ε * (s : ℝ) * Δ / 2) ^ 2 / (2 * (s : ℝ) * γ) by
          dsimp [c]; field_simp; ring, neg_div, neg_div, neg_le_neg_iff]; exact hdiv
    rw [hexp_split] at hpt; refine hpt.trans_eq ?_
    dsimp only [fInd]; rw [Set.indicator_apply]; dsimp only [E_ind, Set.mem_ofPred_eq, cTail]
    split_ifs <;> ring
  · change (∫ ω, (fInd ω + (fun _ ↦ cTail) ω) ∂μ0) = _
    rw [integral_add ((integrable_const 1).indicator hE_meas) (integrable_const cTail),
      show (∫ ω, fInd ω ∂μ0) = μ0.real E_ind by
        dsimp [fInd]; rw [integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one],
      integral_const, probReal_univ, one_smul]

private noncomputable def learnQueueTerm {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) (G : EpsGreedyDetector Θ A X) (θ₀ θStar θ : Θ)
    (ν : ℕ) : ℝ :=
  4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
      (G.ε * paramGap Pobs G.π θ₀ θStar θ) +
    (noChangeMeasure Pobs θ₀ G.toDetector).real {ω | 0 < exploreQueue G θ (ν - 1) ω}

private noncomputable def learnExpSharpTerm {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) (G : EpsGreedyDetector Θ A X) (θ₀ θStar θ : Θ)
    (Dmax r : ℝ) : ℝ :=
  4 * Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 * Real.log G.β /
      (2 * (1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀ * (r + 2 * Dmax ^ 2))) /
    (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
      (8 * (r + 2 * Dmax ^ 2)))) ^ 2

private noncomputable def learnExpTerm {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSpace X] (Pobs : Θ → A → Measure X) (G : EpsGreedyDetector Θ A X)
    (θ₀ θStar θ : Θ) (Dmax r : ℝ) : ℝ :=
  4 / (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
    (8 * (r + 2 * Dmax ^ 2)))) ^ 2

private lemma oracleSharp_nonneg {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSpace X] {Pobs : Θ → A → Measure X}
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {r : ℝ} (hε1 : G.ε < 1)
    (hr : 0 < r) (hμ_pos : 0 < maxMarginalKLReal Pobs θStar θ₀) :
    0 ≤ 8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
      Real.exp (-2 * (1 - G.ε) * Real.log G.β / maxMarginalKLReal Pobs θStar θ₀) /
        (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
      Real.exp (-maxMarginalKLReal Pobs θStar θ₀ * Real.log G.β / (4 * r)) /
        (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) := by
  have : 0 < 1 - G.ε := sub_pos.mpr hε1
  have hlog0 : 0 ≤ Real.log G.β := Real.log_nonneg G.hβ
  have hd1 : 0 < 1 - Real.exp (-(1 - G.ε) ^ 2 / 4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hd2 : 0 < 1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hμ_pos]) (by positivity)))
  positivity

private lemma learnSum_sharp_nonneg {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hStar : θStar ∈ G.Θ₁) (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hε0 : 0 < G.ε) (hr : 0 < r) (ν : ℕ) :
    0 ≤ ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
      (learnQueueTerm Pobs G θ₀ θStar θ ν + learnExpSharpTerm Pobs G θ₀ θStar θ Dmax r) := by
  refine Finset.sum_nonneg fun θ hθf ↦ ?_
  have hΔ := paramGap_pos hSep hKL hStar haStar hπStar
    (hExp θ (Finset.mem_filter.mp hθf).1 (Finset.mem_filter.mp hθf).2)
  have hq_nn : 0 ≤ ∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector :=
    integral_nonneg (exploreQueue_nonneg G θ (ν - 1))
  have hden : 0 < 1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
      (8 * (r + 2 * Dmax ^ 2))) := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hε0, sq_pos_of_pos hΔ]) (by positivity)))
  have : 0 ≤ (noChangeMeasure Pobs θ₀ G.toDetector).real
      {ω | 0 < exploreQueue G θ (ν - 1) ω} := measureReal_nonneg
  dsimp only [learnQueueTerm, learnExpSharpTerm]; positivity

private lemma oracleSharp_le_std {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSpace X] {Pobs : Θ → A → Measure X}
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {r : ℝ} (hε1 : G.ε < 1) (hr : 0 < r)
    (hμ_pos : 0 < maxMarginalKLReal Pobs θStar θ₀) :
    8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        Real.exp (-2 * (1 - G.ε) * Real.log G.β / maxMarginalKLReal Pobs θStar θ₀) /
          (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        Real.exp (-maxMarginalKLReal Pobs θStar θ₀ * Real.log G.β / (4 * r)) /
          (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) ≤
      8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        1 / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        1 / (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) := by
  have h1ε : 0 < 1 - G.ε := sub_pos.mpr hε1
  have hlog0 : 0 ≤ Real.log G.β := Real.log_nonneg G.hβ
  have hd1 : 0 ≤ 1 - Real.exp (-(1 - G.ε) ^ 2 / 4) :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith) (by norm_num)))).le
  have hd2 : 0 ≤ 1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r)) :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hμ_pos]) (by positivity)))).le
  have hdiv1 : Real.exp (-2 * (1 - G.ε) * Real.log G.β / maxMarginalKLReal Pobs θStar θ₀) /
        (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) ≤
      1 / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg h1ε.le hlog0]) hμ_pos.le)) hd1
  have hdiv2 : Real.exp (-maxMarginalKLReal Pobs θStar θ₀ * Real.log G.β / (4 * r)) /
        (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) ≤
      1 / (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hμ_pos.le hlog0])
        (by positivity))) hd2
  linarith

private lemma learnSum_sharp_le_std {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) (G : EpsGreedyDetector Θ A X) (θ₀ θStar : Θ) (Dmax : ℝ) {r : ℝ}
    (hr : 0 < r) (hkl : 0 ≤ maxMarginalKLReal Pobs θStar θ₀) (ν : ℕ) :
    (∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
      (learnQueueTerm Pobs G θ₀ θStar θ ν + learnExpSharpTerm Pobs G θ₀ θStar θ Dmax r)) ≤
      ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
        (learnQueueTerm Pobs G θ₀ θStar θ ν + learnExpTerm Pobs G θ₀ θStar θ Dmax r) := by
  have hlog0 : 0 ≤ Real.log G.β := Real.log_nonneg G.hβ
  refine Finset.sum_le_sum fun θ _ ↦ add_le_add le_rfl ?_
  dsimp only [learnExpSharpTerm, learnExpTerm]
  have hexp : Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 * Real.log G.β /
      (2 * (1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀ * (r + 2 * Dmax ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1ε : 0 ≤ 1 - G.ε := sub_nonneg.mpr G.hε1
    have hden : 0 ≤ 2 * (1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀ * (r + 2 * Dmax ^ 2) := by
      positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) hlog0) hden
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hexp) (sq_nonneg _)

private lemma lintegral_toENNReal_excessDelay_le_sharp_core {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] [Nonempty A]
    [MeasurableSpace X] {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    (∫⁻ ω, ENat.toENNReal (excessDelay G.toDetector ν ω)
        ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
      ENNReal.ofReal
        (8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
          Real.exp (-2 * (1 - G.ε) * Real.log G.β / maxMarginalKLReal Pobs θStar θ₀) /
            (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
          Real.exp (-maxMarginalKLReal Pobs θStar θ₀ * Real.log G.β / (4 * r)) /
            (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
          ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
            (learnQueueTerm Pobs G θ₀ θStar θ ν + learnExpSharpTerm Pobs G θ₀ θStar θ Dmax r)) := by
  let μν := changeMeasure Pobs θ₀ G.toDetector ν θStar
  let μ0 := noChangeMeasure Pobs θ₀ G.toDetector
  let μStar := maxMarginalKLReal Pobs θStar θ₀; let γ := r + 2 * Dmax ^ 2
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have : 0 ≤ Dmax := (hasBoundedMarginalKL_iff.mp hKL).1; have hγ : 0 < γ := by positivity
  have h1ε : 0 < 1 - G.ε := sub_pos.mpr hε1; have hlog0 : 0 ≤ Real.log G.β := Real.log_nonneg G.hβ
  have hfin_max := hLLR.maxMarginalKL_ne_top (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _)
  have hμ_pos : 0 < μStar := maxMarginalKLReal_pos_of_isSeparableChangeSet hSep hfin_max hStar
  have haStar_kl : marginalKLReal Pobs θStar θ₀ (G.optAction θStar) = μStar :=
    haStar.marginalKLReal_eq_maxMarginalKLReal hfin_max
  let x0 : ℝ := 4 * Real.log G.β / ((1 - G.ε) * μStar)
  let M : ℕ := max 1 ⌈x0⌉₊; let K₂ : ℕ := 2 * M
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_ge_x0 : x0 ≤ (M : ℝ) := (Nat.le_ceil x0).trans (by exact_mod_cast le_max_right 1 ⌈x0⌉₊)
  have hK₂_ge : 8 * Real.log G.β / ((1 - G.ε) * μStar) ≤ (K₂ : ℝ) := by
    have h2 : 2 * x0 = 8 * Real.log G.β / ((1 - G.ε) * μStar) := by dsimp [x0]; ring
    have hc : (K₂ : ℝ) = 2 * (M : ℝ) := by dsimp [K₂]; push_cast; ring
    linarith
  have hK₂_le : (K₂ : ℝ) ≤ 8 * Real.log G.β / ((1 - G.ε) * μStar) + 2 := by
    have hM_le : (M : ℝ) ≤ x0 + 1 := by
      dsimp [M]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith [show 0 ≤ x0 by dsimp [x0]; positivity])
        (Nat.ceil_lt_add_one (by dsimp [x0]; positivity)).le
    have hc : (K₂ : ℝ) = 2 * (M : ℝ) := by dsimp [K₂]; push_cast; ring
    have h2 : 2 * x0 = 8 * Real.log G.β / ((1 - G.ε) * μStar) := by dsimp [x0]; ring
    linarith
  let Fset := G.Θ₁.filter (fun θ ↦ G.optAction θ ≠ G.optAction θStar)
  have hΔ_pos : ∀ θ ∈ Fset, 0 < paramGap Pobs G.π θ₀ θStar θ := fun θ hθf ↦ paramGap_pos hSep hKL
    hStar haStar hπStar (hExp θ (Finset.mem_filter.mp hθf).1 (Finset.mem_filter.mp hθf).2)
  let cCoin : ℝ := (1 - G.ε) ^ 2 / 4; have hcCoin : 0 < cCoin := by dsimp [cCoin]; positivity
  let cExp : ℝ := (1 - G.ε) * μStar ^ 2 / (32 * r)
  have hcExp : 0 < cExp := by dsimp [cExp]; positivity
  let cLearn : Θ → ℝ := fun θ ↦ G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 / (8 * γ)
  have hcLearn : ∀ θ ∈ Fset, 0 < cLearn θ := fun θ hθf ↦ by
    have := hΔ_pos θ hθf; dsimp [cLearn]; positivity
  let qTail : Θ → ℕ → ℝ := fun θ n ↦
    μ0.real {ω | (n : ℝ) < 4 * exploreQueue G θ (ν - 1) ω / (G.ε * paramGap Pobs G.π θ₀ θStar θ)}
  have hqTail : ∀ θ ∈ Fset, Summable (qTail θ) ∧ (∑' n : ℕ, qTail θ n) ≤
      4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂μ0) / (G.ε * paramGap Pobs G.π θ₀ θStar θ) +
        μ0.real {ω | 0 < exploreQueue G θ (ν - 1) ω} := fun θ hθf ↦ by
    have hθ := (Finset.mem_filter.mp hθf).1; have hΔ := hΔ_pos θ hθf
    let Y := fun ω ↦ 4 * exploreQueue G θ (ν - 1) ω / (G.ε * paramGap Pobs G.π θ₀ θStar θ)
    obtain ⟨hsum_Y, hle_Y⟩ := tsum_measureReal_nat_lt_le (μ := μ0) (Y := Y)
      ((measurable_const.mul (measurable_exploreQueue G hθ (ν - 1))).div_const _)
      (fun ω ↦ div_nonneg (mul_nonneg (by norm_num) (exploreQueue_nonneg G θ _ ω))
        (mul_pos hε0 hΔ).le)
      (((integrable_exploreQueue_noChangeMeasure G hLLR hθ (hobs θ hθ) (ν - 1)).const_mul
        4).div_const _)
    refine ⟨hsum_Y, hle_Y.trans ?_⟩
    rw [show {ω | 0 < Y ω} = {ω | 0 < exploreQueue G θ (ν - 1) ω} by
        ext ω; simp only [Set.mem_ofPred_eq, Y, div_pos_iff_of_pos_right (mul_pos hε0 hΔ)]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      show ∫ ω, Y ω ∂μ0 = 4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂μ0) /
        (G.ε * paramGap Pobs G.π θ₀ θStar θ) by dsimp [Y]; rw [integral_div, integral_const_mul]]
    exact (add_comm _ _).le
  let tailB : ℕ → ℝ := fun m ↦ Real.exp (-cCoin * ((K₂ + m : ℕ) : ℝ)) +
    Real.exp (-cExp * ((K₂ + m : ℕ) : ℝ)) + ∑ θ ∈ Fset, (qTail θ (K₂ + m - 2) +
      (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
        Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ)))
  have htail_nn : ∀ m, 0 ≤ tailB m := fun m ↦ add_nonneg (add_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le) (Finset.sum_nonneg fun θ hθf ↦ add_nonneg measureReal_nonneg <|
    mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by linarith [hcLearn θ hθf]))).le) (Real.exp_pos _).le)
  have hs1 := (exp_shifted_tsum hcCoin K₂).1; have hs2 := (exp_shifted_tsum hcExp K₂).1
  have hs_q : ∀ θ ∈ Fset, Summable (fun m : ℕ ↦ qTail θ (K₂ + m - 2)) := fun θ hθf ↦ by
    rw [show (fun m : ℕ ↦ qTail θ (K₂ + m - 2)) = fun m : ℕ ↦ qTail θ (m + (K₂ - 2)) by
      ext m; congr 1; dsimp [K₂]; omega]
    exact (summable_nat_add_iff (K₂ - 2)).mpr (hqTail θ hθf).1
  have hs_e : ∀ θ ∈ Fset, Summable (fun m : ℕ ↦ (2 * Real.exp (-cLearn θ * (M : ℝ)) /
      (1 - Real.exp (-cLearn θ))) * Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ))) := fun θ hθf ↦
    (tsum_exp_neg_mul_div_two (hcLearn θ hθf)).1.mul_left _
  have hs3 : ∀ θ ∈ Fset, Summable (fun m : ℕ ↦ qTail θ (K₂ + m - 2) +
      (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
        Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ))) := fun θ hθf ↦ (hs_q θ hθf).add (hs_e θ hθf)
  have hprob_le : ∀ m : ℕ,
      μν.real {ω | ((K₂ + m : ℕ) : WithTop ℕ) < excessDelay G.toDetector ν ω} ≤ tailB m := by
    intro m; let k := K₂ + m; have hk2 : 2 ≤ k := by dsimp [k, K₂]; omega
    have hk_ge_8 : 8 * Real.log G.β / ((1 - G.ε) * μStar) ≤ (k : ℝ) :=
      hK₂_ge.trans (by exact_mod_cast Nat.le_add_right K₂ m)
    have h3 : μν.real {ω | (k : WithTop ℕ) < excessDelay G.toDetector ν ω} ≤
        μν.real (goodCoinEvent G ν k)ᶜ + μν.real (badExploitEvent Pobs θ₀ G θStar ν k) +
          μν.real (⋃ s ∈ Finset.Ico (k / 2) k, exploreBadEvent G θStar (ν - 1 + s)) := by
      refine (measureReal_mono (excessDelay_gt_subset_badEvents Pobs θ₀ G hStar
        (hobs θStar hStar) hν k) (measure_ne_top _ _)).trans ?_
      linarith [measureReal_union_le (μ := μν) ((⋃ s ∈ Finset.Ico (k / 2) k,
          exploreBadEvent G θStar (ν - 1 + s)) ∪ (goodCoinEvent G ν k)ᶜ)
          (badExploitEvent Pobs θ₀ G θStar ν k), measureReal_union_le (μ := μν)
          (⋃ s ∈ Finset.Ico (k / 2) k, exploreBadEvent G θStar (ν - 1 + s))
          (goodCoinEvent G ν k)ᶜ]
    have hcoin_le : μν.real (goodCoinEvent G ν k)ᶜ ≤ Real.exp (-cCoin * (k : ℝ)) :=
      (measureReal_compl_goodCoinEvent_le_exp_div_four G θ₀ θStar ν k).trans_eq
        (by dsimp [cCoin]; congr 1; ring)
    have hexp_le : μν.real (badExploitEvent Pobs θ₀ G θStar ν k) ≤ Real.exp (-cExp * (k : ℝ)) := by
      have hk_ge_4 : 4 * Real.log G.β /
          ((1 - G.ε) * marginalKLReal Pobs θStar θ₀ (G.optAction θStar)) ≤ (k : ℝ) := by
        rw [haStar_kl]
        exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hk_ge_8
      have hch := measureReal_badExploitEvent_le G hLLR hStar hε1 hν (by omega)
        (by rwa [haStar_kl]) hk_ge_4
      rw [haStar_kl] at hch; refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hdiv_ge := (div_le_iff₀ (mul_pos h1ε hμ_pos)).mp hk_ge_8
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hdiv := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith :
        (k : ℝ) * (1 - G.ε) * μStar / 8 ≤ (k : ℝ) * (1 - G.ε) * μStar / 4 - Real.log G.β) 2)
        (by positivity : 0 ≤ (k : ℝ) * (1 - G.ε) * r / 2)
      rw [show -cExp * (k : ℝ) = -((k : ℝ) * (1 - G.ε) * μStar / 8) ^ 2 /
          ((k : ℝ) * (1 - G.ε) * r / 2) by dsimp [cExp]; field_simp; ring,
        neg_div, neg_div, neg_le_neg_iff]; exact hdiv
    have hbad_le : μν.real (⋃ s ∈ Finset.Ico (k / 2) k, exploreBadEvent G θStar (ν - 1 + s)) ≤
        ∑ θ ∈ Fset, (qTail θ (k - 2) +
          (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
            Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ))) := by
      refine (measureReal_biUnion_exploreBadEvent_le G hKL hLLR hStar hobs ν
        (S := Finset.Ico (k / 2) k) fun s hs ↦ by have := (Finset.mem_Ico.mp hs).1; omega).trans
        (Finset.sum_le_sum fun θ hθf ↦ ?_)
      have hθ := (Finset.mem_filter.mp hθf).1; have hΔ := hΔ_pos θ hθf; have hc := hcLearn θ hθf
      have hexp_split : Real.exp (-cLearn θ * ((k / 2 : ℕ) : ℝ)) =
          Real.exp (-cLearn θ * (M : ℝ)) * Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ)) := by
        rw [show k / 2 = M + m / 2 from Nat.mul_add_div two_pos M m, Nat.cast_add, ← Real.exp_add]
        congr 1; ring
      have ht1 : (∑ s ∈ Finset.Ico (k / 2) k, Real.exp (-(G.ε ^ 2 * (s : ℝ) *
          (paramGap Pobs G.π θ₀ θStar θ) ^ 2) / (2 * (r + Dmax ^ 2)))) ≤
          (Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
            Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ)) := by
        refine ((Finset.sum_le_sum fun s _ ↦ Real.exp_le_exp.mpr ?_).trans
          (sum_Ico_exp_neg_mul_le hc (k / 2) k)).trans_eq (by rw [hexp_split]; ring)
        have hdiv := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ G.ε ^ 2 * (s : ℝ) * (paramGap Pobs G.π θ₀ θStar θ) ^ 2)
          (by positivity) (by dsimp [γ]; nlinarith [sq_nonneg Dmax] : 2 * (r + Dmax ^ 2) ≤ 8 * γ)
        rw [show -cLearn θ * (s : ℝ) = -(G.ε ^ 2 * (s : ℝ) *
            (paramGap Pobs G.π θ₀ θStar θ) ^ 2) / (8 * γ) by dsimp [cLearn]; ring,
          neg_div, neg_div, neg_le_neg_iff]; exact hdiv
      have ht2 := integral_clamped_window_le G hθ hε0 hΔ hγ ν M m hk2
      change _ + ∫ ω, min 1 (∑ s ∈ Finset.Ico (k / 2) k, _) ∂μ0 ≤ _
      linarith [ht1, ht2, show (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
        Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ)) =
        (Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
          Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ)) * 2 by ring]
    dsimp only [tailB]; linarith
  refine (lintegral_tail_le_of_pointwise (measurableSet_lt_excessDelay G.toDetector hν) htail_nn
    ((hs1.add hs2).add (summable_sum hs3)) hprob_le).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (∑' m : ℕ, tailB m) = (∑' m : ℕ, Real.exp (-cCoin * ((K₂ + m : ℕ) : ℝ))) +
      (∑' m : ℕ, Real.exp (-cExp * ((K₂ + m : ℕ) : ℝ))) + ∑ θ ∈ Fset, ∑' m : ℕ,
        (qTail θ (K₂ + m - 2) + (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
          Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ))) from by
    dsimp only [tailB]; rw [Summable.tsum_add (hs1.add hs2) (summable_sum hs3),
      Summable.tsum_add hs1 hs2, Summable.tsum_finsetSum hs3],
    (exp_shifted_tsum hcCoin K₂).2, (exp_shifted_tsum hcExp K₂).2]
  have hcoin_b : Real.exp (-cCoin * (K₂ : ℝ)) / (1 - Real.exp (-cCoin)) ≤
      Real.exp (-2 * (1 - G.ε) * Real.log G.β / μStar) / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) := by
    rw [show -(1 - G.ε) ^ 2 / 4 = -cCoin by dsimp [cCoin]; ring]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
    have := mul_le_mul_of_nonneg_left hK₂_ge hcCoin.le
    have : cCoin * (8 * Real.log G.β / ((1 - G.ε) * μStar)) =
        2 * (1 - G.ε) * Real.log G.β / μStar := by dsimp [cCoin]; field_simp; ring
    linarith [show -2 * (1 - G.ε) * Real.log G.β / μStar =
      -(2 * (1 - G.ε) * Real.log G.β / μStar) by ring]
  have hexp_b : Real.exp (-cExp * (K₂ : ℝ)) / (1 - Real.exp (-cExp)) ≤
      Real.exp (-μStar * Real.log G.β / (4 * r)) /
        (1 - Real.exp (-(1 - G.ε) * μStar ^ 2 / (32 * r))) := by
    rw [show -(1 - G.ε) * μStar ^ 2 / (32 * r) = -cExp by dsimp [cExp]; ring]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
    have := mul_le_mul_of_nonneg_left hK₂_ge hcExp.le
    have : cExp * (8 * Real.log G.β / ((1 - G.ε) * μStar)) = μStar * Real.log G.β / (4 * r) := by
      dsimp [cExp]; field_simp; ring
    linarith [show -μStar * Real.log G.β / (4 * r) = -(μStar * Real.log G.β / (4 * r)) by ring]
  have hsum : (∑ θ ∈ Fset, ∑' m : ℕ, (qTail θ (K₂ + m - 2) +
      (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
        Real.exp (-cLearn θ * ((m / 2 : ℕ) : ℝ)))) ≤
      ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
        (learnQueueTerm Pobs G θ₀ θStar θ ν + learnExpSharpTerm Pobs G θ₀ θStar θ Dmax r) := by
    refine Finset.sum_le_sum fun θ hθf ↦ ?_
    have hc := hcLearn θ hθf
    rw [Summable.tsum_add (hs_q θ hθf) (hs_e θ hθf), tsum_mul_left,
      (tsum_exp_neg_mul_div_two hc).2]
    have hq_b : (∑' m : ℕ, qTail θ (K₂ + m - 2)) ≤ learnQueueTerm Pobs G θ₀ θStar θ ν := by
      rw [show (fun m : ℕ ↦ qTail θ (K₂ + m - 2)) = fun m : ℕ ↦ qTail θ (m + (K₂ - 2)) by
        ext m; congr 1; dsimp [K₂]; omega]
      have hsub := (hqTail θ hθf).1.sum_add_tsum_nat_add (K₂ - 2)
      have hnn : 0 ≤ ∑ i ∈ Finset.range (K₂ - 2), qTail θ i :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      dsimp only [learnQueueTerm]; linarith [(hqTail θ hθf).2]
    have hlearn_b :
        (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
            (2 / (1 - Real.exp (-cLearn θ))) ≤
          learnExpSharpTerm Pobs G θ₀ θStar θ Dmax r := by
      have hden_ne : 1 - Real.exp (-cLearn θ) ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
      rw [show (2 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ))) *
          (2 / (1 - Real.exp (-cLearn θ))) =
          4 * Real.exp (-cLearn θ * (M : ℝ)) / (1 - Real.exp (-cLearn θ)) ^ 2 by
        field_simp; ring]
      have hexp_le : -cLearn θ * (M : ℝ) ≤
          -G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 * Real.log G.β /
            (2 * (1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀ * (r + 2 * Dmax ^ 2)) := by
        have h1 : -cLearn θ * (M : ℝ) ≤ -cLearn θ * x0 := by
          nlinarith [mul_le_mul_of_nonneg_left hM_ge_x0 hc.le]
        have h2 : -cLearn θ * x0 = -G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 * Real.log G.β /
            (2 * (1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀ * (r + 2 * Dmax ^ 2)) := by
          dsimp only [cLearn, x0, μStar, γ]; field_simp; ring
        linarith
      dsimp only [learnExpSharpTerm]
      rw [show -G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 / (8 * (r + 2 * Dmax ^ 2)) =
          -cLearn θ by dsimp only [cLearn, γ]; ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)) (sq_nonneg _)
    exact add_le_add hq_b hlearn_b
  linarith [hK₂_le, hcoin_b, hexp_b, hsum]

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [Fintype A]
  [MeasurableSingletonClass A] [MeasurableSpace X]
  {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]

/-- Almost-sure finiteness of the $\epsilon$-GCD stopping time under the post-change measure
$\mathbb{P}^{(\nu, \theta^*)}$ for all $\epsilon \in (0, 1)$ and $\nu \ge 1$. -/
theorem EpsGreedyDetector.changeMeasure_stoppingTime_eq_top
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    changeMeasure Pobs θ₀ G.toDetector ν θStar {ω | stoppingTime G.toDetector ω = ⊤} = 0 := by
  classical
  have : Nonempty A := ⟨G.optAction θStar⟩
  have hlt_top := (lintegral_toENNReal_excessDelay_le_sharp_core G hSep hKL hLLR hStar haStar
    hπStar hExp hobs hε0 hε1 hν).trans_lt ENNReal.ofReal_lt_top
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_lt_top
    ((measurable_of_countable _).comp (measurable_excessDelay G.toDetector ν)) hlt_top.ne))
  rw [Set.mem_ofPred_eq] at hω
  have hex : excessDelay G.toDetector ν ω = ⊤ := by
    rw [excessDelay_def, hω, Nat.cast_withTop, WithTop.top_sub_coe]
  rw [Set.mem_ofPred_eq, not_lt, top_le_iff]
  change ENat.toENNReal (excessDelay G.toDetector ν ω) = ⊤
  rw [hex]; exact ENat.toENNReal_top

/-- Integrability of `(excessDelay G.toDetector ν ·).untopA` under the post-change measure
$\mathbb{P}^{(\nu, \theta^*)}$ for all $\epsilon \in (0, 1)$ and $\nu \ge 1$. -/
theorem EpsGreedyDetector.integrable_untopA_excessDelay
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    Integrable (fun ω ↦ ((excessDelay G.toDetector ν ω).untopA : ℝ))
      (changeMeasure Pobs θ₀ G.toDetector ν θStar) := by
  classical
  have : Nonempty A := ⟨G.optAction θStar⟩
  have hm : Measurable (fun ω ↦ ((excessDelay G.toDetector ν ω).untopA : ℝ)) :=
    (measurable_of_countable _).comp
      ((measurable_of_countable _).comp (measurable_excessDelay G.toDetector ν))
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
  refine (lintegral_mono fun ω ↦ ?_).trans_lt ((lintegral_toENNReal_excessDelay_le_sharp_core
    G hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1 hν).trans_lt ENNReal.ofReal_lt_top)
  rcases eq_or_ne (excessDelay G.toDetector ν ω) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [show ((excessDelay G.toDetector ν ω).untopA : ℕ) = k by rw [← hk]; rfl,
      show ENat.toENNReal (excessDelay G.toDetector ν ω) = (k : ℝ≥0∞) by
        rw [← hk]; exact ENat.toENNReal_coe k, ENNReal.ofReal_natCast]

/-- Sharper non-asymptotic upper bound on the expected excess detection delay of $\epsilon$-GCD
retaining the explicit $\beta$-dependent exponential decay factors. -/
theorem EpsGreedyDetector.integral_excessDelay_le_sharp [DecidableEq A] [Nonempty A]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
      8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        Real.exp (-2 * (1 - G.ε) * Real.log G.β / maxMarginalKLReal Pobs θStar θ₀) /
          (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        Real.exp (-maxMarginalKLReal Pobs θStar θ₀ * Real.log G.β / (4 * r)) /
          (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
        ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
          (4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
              (G.ε * paramGap Pobs G.π θ₀ θStar θ) +
            (noChangeMeasure Pobs θ₀ G.toDetector).real
              {ω | 0 < exploreQueue G θ (ν - 1) ω} +
            4 * Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 * Real.log G.β /
                (2 * (1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀ * (r + 2 * Dmax ^ 2))) /
              (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
                (8 * (r + 2 * Dmax ^ 2)))) ^ 2) := by
  have hlint := lintegral_toENNReal_excessDelay_le_sharp_core G hSep hKL hLLR hStar haStar
    hπStar hExp hobs hε0 hε1 hν
  rw [lintegral_toENNReal_excessDelay_eq_ofReal_integral
    (G.changeMeasure_stoppingTime_eq_top hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1 hν)
    (G.integrable_untopA_excessDelay hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1 hν)]
    at hlint
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have hμ_pos : 0 < maxMarginalKLReal Pobs θStar θ₀ := maxMarginalKLReal_pos_of_isSeparableChangeSet
    hSep (hLLR.maxMarginalKL_ne_top (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _)) hStar
  have hor := oracleSharp_nonneg G hε1 hr hμ_pos
  have hsum := learnSum_sharp_nonneg G hSep hKL hStar haStar hπStar hExp hε0 hr ν
  dsimp only [learnQueueTerm, learnExpSharpTerm] at hlint hsum
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hor hsum)).mp hlint

/-- Non-asymptotic expected excess detection delay upper bound for $\epsilon$-GCD at changepoint
$\nu \ge 1$ for all $\epsilon \in (0, 1)$, with explicit $\beta$-independent additive overhead. -/
theorem EpsGreedyDetector.integral_excessDelay_le [DecidableEq A] [Nonempty A]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
      8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        1 / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        1 / (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
        ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
          (4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
              (G.ε * paramGap Pobs G.π θ₀ θStar θ) +
            (noChangeMeasure Pobs θ₀ G.toDetector).real
              {ω | 0 < exploreQueue G θ (ν - 1) ω} +
            4 / (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
              (8 * (r + 2 * Dmax ^ 2)))) ^ 2) := by
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have hμ_pos : 0 < maxMarginalKLReal Pobs θStar θ₀ := maxMarginalKLReal_pos_of_isSeparableChangeSet
    hSep (hLLR.maxMarginalKL_ne_top (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _)) hStar
  have hor := oracleSharp_le_std G hε1 hr hμ_pos
  have hsum := learnSum_sharp_le_std Pobs G θ₀ θStar Dmax hr hμ_pos.le ν
  dsimp only [learnQueueTerm, learnExpSharpTerm, learnExpTerm] at hsum
  exact (G.integral_excessDelay_le_sharp hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1
    hν).trans (add_le_add hor hsum)

/-- Specialization of `EpsGreedyDetector.integral_excessDelay_le` to changepoint $\nu = 1$, where
all initial exploration queues $Q_1^{(1)}(\theta) = 0$ vanish identically. -/
theorem EpsGreedyDetector.integral_excessDelay_one_le [DecidableEq A] [Nonempty A]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπStar : G.π (G.optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) :
    (∫ ω, ((excessDelay G.toDetector 1 ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ G.toDetector 1 θStar)) ≤
      8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        1 / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        1 / (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
        ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
          4 / (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
            (8 * (r + 2 * Dmax ^ 2)))) ^ 2 := by
  refine (G.integral_excessDelay_le hSep hKL hLLR hStar haStar hπStar hExp hobs
    hε0 hε1 le_rfl).trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun θ _ ↦ by simp [exploreQueue_zero]

/-- Specialization of `EpsGreedyDetector.integral_excessDelay_le` under full-support exploration
`∀ a : A, G.π a ≠ 0`. -/
theorem EpsGreedyDetector.integral_excessDelay_le_of_fullSupport [DecidableEq A] [Nonempty A]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπ : ∀ a : A, G.π a ≠ 0)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
      8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        1 / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        1 / (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
        ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
          (4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
              (G.ε * paramGap Pobs G.π θ₀ θStar θ) +
            (noChangeMeasure Pobs θ₀ G.toDetector).real
              {ω | 0 < exploreQueue G θ (ν - 1) ω} +
            4 / (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
              (8 * (r + 2 * Dmax ^ 2)))) ^ 2) := by
  refine G.integral_excessDelay_le hSep hKL hLLR hStar haStar (hπ _) (fun θ hθ hne ↦ ?_)
    hobs hε0 hε1 hν
  have hgap := paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl))
  rw [paramGap_eq_half_min] at hgap; exact lt_of_lt_of_le (by linarith) (min_le_right _ _)

/-- Almost-sure finiteness and integrability of excess detection delay for `mkEpsGreedyLLR`. -/
theorem mkEpsGreedyLLR_stoppingTime_eq_top_and_integrable [Nonempty A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {β : ℝ} (hβ : 1 ≤ β) (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν) :
    let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
    changeMeasure Pobs θ₀ G.toDetector ν θStar {ω | stoppingTime G.toDetector ω = ⊤} = 0 ∧
      Integrable (fun ω ↦ ((excessDelay G.toDetector ν ω).untopA : ℝ))
        (changeMeasure Pobs θ₀ G.toDetector ν θStar) := by
  let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
  have haStar := mkEpsGreedyLLR_isMostInformativeAction Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π θStar
  have hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x :=
    fun θ _ x a ↦ mkEpsGreedyLLR_obsFun Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π θ x a
  exact ⟨G.changeMeasure_stoppingTime_eq_top hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1 hν,
    G.integrable_untopA_excessDelay hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1 hν⟩

/-- Combined false-alarm admissibility and non-asymptotic post-change expected detection delay
bound for the canonical log-likelihood-ratio $\epsilon$-GCD detector `mkEpsGreedyLLR`. -/
theorem epsGreedy_false_alarm_and_detection_delay [DecidableEq A] [Nonempty A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {β : ℝ} (hβ : 1 ≤ β) (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ) :
    let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
    (∀ {m : ℕ} {α : ℝ}, 0 < α → ((m : ℝ) * (Θ₁.card : ℝ)) / α ≤ β →
      IsFalseAlarmAdmissible Pobs θ₀ G.toDetector m α) ∧
    (∀ {ν : ℕ}, 1 ≤ ν →
      (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
        8 * Real.log β / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
          1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
          1 / (1 - Real.exp (-(1 - ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
          ∑ θ ∈ Θ₁ with G.optAction θ ≠ G.optAction θStar,
            (4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
                (ε * paramGap Pobs π θ₀ θStar θ) +
              (noChangeMeasure Pobs θ₀ G.toDetector).real
                {ω | 0 < exploreQueue G θ (ν - 1) ω} +
              4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
                (8 * (r + 2 * Dmax ^ 2)))) ^ 2)) := by
  let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
  have haStar := mkEpsGreedyLLR_isMostInformativeAction Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π θStar
  have hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x :=
    fun θ _ x a ↦ mkEpsGreedyLLR_obsFun Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π θ x a
  exact ⟨fun hα hβ_ge ↦ G.isFalseAlarmAdmissible hLLR hobs hα hβ_ge, fun hν ↦
    G.integral_excessDelay_le hSep hKL hLLR hStar haStar hπStar hExp hobs hε0 hε1 hν⟩

/-- Full-support exploration specialization of `epsGreedy_false_alarm_and_detection_delay`. -/
theorem epsGreedy_false_alarm_and_detection_delay_of_fullSupport [DecidableEq A] [Nonempty A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {β : ℝ} (hβ : 1 ≤ β) (π : PMF A) (hπ : ∀ a : A, π a ≠ 0)
    {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) :
    let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
    (∀ {m : ℕ} {α : ℝ}, 0 < α → ((m : ℝ) * (Θ₁.card : ℝ)) / α ≤ β →
      IsFalseAlarmAdmissible Pobs θ₀ G.toDetector m α) ∧
    (∀ {ν : ℕ}, 1 ≤ ν →
      (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
        8 * Real.log β / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
          1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
          1 / (1 - Real.exp (-(1 - ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
          ∑ θ ∈ Θ₁ with G.optAction θ ≠ G.optAction θStar,
            (4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
                (ε * paramGap Pobs π θ₀ θStar θ) +
              (noChangeMeasure Pobs θ₀ G.toDetector).real
                {ω | 0 < exploreQueue G θ (ν - 1) ω} +
              4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
                (8 * (r + 2 * Dmax ^ 2)))) ^ 2)) := by
  refine epsGreedy_false_alarm_and_detection_delay Pobs hΘ₁ hε0 hε1 hβ π hSep hKL hLLR hStar
    (hπ _) fun θ hθ hne ↦ ?_
  have hgap := paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl))
  rw [paramGap_eq_half_min] at hgap; exact lt_of_lt_of_le (by linarith) (min_le_right _ _)

end TailSummation

end

end Papers.arxiv_2107_10492
