module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.NoBufferPreempt.Stationary

/-!
# Bufferless Preemptive Relay Stationary AoI Distribution ($\Delta_{NB}^P$)

This module formalizes the steady-state Age of Information (AoI) marginal distribution
$\Delta_{NB}^P$ of Section III-A (Theorem 3, Equations (4)–(5)) and Appendix B (Equations (49)–(54))
of `arXiv:2107.01833v2` under standard Lean axioms, for the relay-assisted status updating system
with no relay buffer and packet preemption at the relay.

## Main declarations

* Unconditional marginal AoI probability mass function (Equation (4)):
  `aoiPMFNBP`, `aoiPMFNBP_def`, `aoiPMFNBP_zero`, `aoiPMFNBP_of_one_le`, `aoiPMFNBP_eq_sum_range`,
  `aoiPMFNBP_one`, `tsum_ite_fst_piNBP`, `aoiPMFNBP_pos`, `aoiPMFNBP_nonneg`, `hasSum_aoiPMFNBP`,
  `tsum_aoiPMFNBP`.
* Canonical `PMF ℕ` carrier and first-coordinate marginal bridge from `stationaryPMFNBP`:
  `aoiDistributionNBP`, `aoiDistributionNBP_def`, `aoiDistributionNBP_apply`,
  `toMeasure_aoiDistributionNBP_real_singleton`, `map_fst_stationaryPMFNBP`.
* Auxiliary coefficients, cancellation identities, and non-resonant closed form (Theorem 3,
  Equation (5); Appendix B, Equations (49)–(54)):
  `xiNBP`, `xiNBP_def`, `eta₁NBP`, `eta₁NBP_def`, `eta₂NBP`, `eta₂NBP_def`,
  `one_sub_delta_add_eta₁NBP`, `eta₂NBP_eq_xiNBP`, `xiNBP_eq_neg_one_sub_mul_eta_div`,
  `delta_mul_div_sub_one_eq`, `one_sub_delta_div_mul_eq`,
  `eta₁NBP_add_xiNBP_add_eq_zero`, `eta₁NBP_add_eta₂NBP_add_eq_zero`, `sum_piNBP_Ico_eta₂`,
  `sum_piNBP_Ico`, `aoiPMFNBP_eq_three_term`, `aoiPMFNBP_eq`,
  `toMeasure_aoiDistributionNBP_real_singleton_eq`.
* Resonant closed-form expressions and genuine-carrier resonant counterexamples:
  `sum_piNBP_Ico_resonant`, `aoiPMFNBP_eq_resonant`,
  `toMeasure_aoiDistributionNBP_real_singleton_eq_resonant`, `delta_eq_resonant_nbp`,
  `not_exists_eq3_geometric_nbp_resonant`, `not_exists_eq5_geometric_nbp_resonant`,
  `not_exists_eq5_geometric_stationaryPMFNBP_resonant`.

## Source correspondence

* Section III-A, Equation (4): marginalization $\Pr\{\Delta_{NB}^P = n\} = \pi_{(n,0)} +
  \sum_{m=1}^{n-1} \pi_{(n,m)}$ of the two-dimensional stationary state law onto the destination
  age coordinate, with boundary value $\Pr\{\Delta_{NB}^P = 1\} = p P_1$.
* Section III-A, Theorem 3, Equation (5): two-geometric-term closed form for
  $\Pr\{\Delta_{NB}^P = n\}$ ($n \ge 1$) in the non-resonant regime
  $\delta \ne (1 - p P_1)(1 - P_3)$.
* Appendix B, Equations (49)–(54): row summation of $\pi_{(n,m)}$ over $1 \le m \le n - 1$,
  three-term decomposition in powers of $\delta$, $(1 - p P_1)(1 - P_3)$, and $(1 - P_3)\delta$,
  identification $\eta_2 = \xi$, and exact algebraic cancellation
  $\eta_1 + \eta_2 + p(1 - P_1)P_2 = 0$.

## Formalization Notes

* Theorem 3, Equation (5) (and Appendix B, Equations (49)–(53)) of `arXiv:2107.01833v2` divides by
  $(1 - p P_1) P_3 - p (1 - P_1) P_2 = \delta - (1 - p P_1)(1 - P_3)$, which vanishes on the
  codimension-one resonant locus $\delta = (1 - p P_1)(1 - P_3)$ inside $(0, 1)^4$ (for instance
  at $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26)$ satisfying $0 < P_1 < P_3 < P_2 < 1$). On this
  locus, neither $\pi_{(n,1)}$ (`not_exists_eq3_geometric_nbp_resonant`) nor
  $\Pr\{\Delta_{NB}^P = n\}$ (`not_exists_eq5_geometric_nbp_resonant`) admits the pure geometric
  functional form of Equations (3) and (5) for any real constants $A, B$; instead,
  $\Pr\{\Delta_{NB}^P = n\}$ acquires an arithmetico-geometric term (`aoiPMFNBP_eq_resonant`).
  Defining `aoiPMFNBP` unconditionally from the division-free stationary distribution `piNBP`
  ensures positivity, normalization, and the marginal bridge `map_fst_stationaryPMFNBP` across all
  $(p, P_1, P_2, P_3) \in (0, 1)^4$.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Unconditional Marginal AoI PMF (Section III-A, Equation (4)) -/

/-- Steady-state Age of Information probability mass function $\Pr\{\Delta_{NB}^P = n\}$ on
$\mathbb{N}$ for the bufferless preemptive relay system, defined unconditionally via marginalization
of the division-free two-dimensional stationary distribution `piNBP`. -/
noncomputable def aoiPMFNBP (p P₁ P₂ P₃ : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    piNBP p P₁ P₂ P₃ (n, 0) + ∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)
  else 0

/-- Definitional unfolding of `aoiPMFNBP`. -/
lemma aoiPMFNBP_def (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    aoiPMFNBP p P₁ P₂ P₃ n =
      if 1 ≤ n then
        piNBP p P₁ P₂ P₃ (n, 0) + ∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)
      else 0 := by rfl

/-- `aoiPMFNBP` vanishes at age $0$. -/
@[simp, grind =]
lemma aoiPMFNBP_zero (p P₁ P₂ P₃ : ℝ) : aoiPMFNBP p P₁ P₂ P₃ 0 = 0 := by
  simp [aoiPMFNBP_def]

/-- Marginal row-sum expression for `aoiPMFNBP p P₁ P₂ P₃ n` when $n \ge 1$. -/
lemma aoiPMFNBP_of_one_le (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNBP p P₁ P₂ P₃ n =
      piNBP p P₁ P₂ P₃ (n, 0) + ∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m) := by
  simp [aoiPMFNBP_def, hn]

/-- Uniform finite-range sum representation $\mathrm{aoiPMFNBP}(n) = \sum_{m=0}^{n-1} \pi_{(n,m)}$
for every $n \in \mathbb{N}$. -/
lemma aoiPMFNBP_eq_sum_range (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    aoiPMFNBP p P₁ P₂ P₃ n = ∑ m ∈ Finset.range n, piNBP p P₁ P₂ P₃ (n, m) := by
  rcases n with _ | k
  · simp
  · rw [aoiPMFNBP_of_one_le p P₁ P₂ P₃ (by omega : 1 ≤ k + 1), ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]

/-- Boundary evaluation $\Pr\{\Delta_{NB}^P = 1\} = p P_1$. -/
@[simp, grind =]
theorem aoiPMFNBP_one (p P₁ P₂ P₃ : ℝ) : aoiPMFNBP p P₁ P₂ P₃ 1 = p * P₁ := by
  rw [aoiPMFNBP_def]
  simp [piNBP_one_zero]

/-- Fiber summation identity on `State2D`: summing `piNBP` over all valid states
$s = (i, m) \in S_1$ with destination age $i = n$ yields `aoiPMFNBP p P₁ P₂ P₃ n`. -/
theorem tsum_ite_fst_piNBP (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    (∑' s : State2D, if s.1.1 = n then piNBP p P₁ P₂ P₃ s.1 else 0) =
      aoiPMFNBP p P₁ P₂ P₃ n := by
  let f : {m // m ∈ Finset.range n} → State2D :=
    fun m ↦ ⟨(n, m.1), by rw [isValidState2D_iff]; exact Finset.mem_range.mp m.2⟩
  rw [tsum_eq_sum (s := (Finset.range n).attach.image f) fun s hs ↦ by
    by_cases hsn : s.1.1 = n
    · exfalso
      apply hs
      rcases s with ⟨⟨i, m⟩, hvalid⟩
      dsimp at hsn
      subst hsn
      rw [isValidState2D_iff] at hvalid
      exact Finset.mem_image.mpr ⟨⟨m, Finset.mem_range.mpr hvalid⟩, Finset.mem_attach _ _, rfl⟩
    · simp [hsn]]
  rw [Finset.sum_image fun a _ b _ hab ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj hab)).2]
  have hcongr :
      (∑ x ∈ (Finset.range n).attach, if (f x).1.1 = n then piNBP p P₁ P₂ P₃ (f x).1 else 0) =
        ∑ x ∈ (Finset.range n).attach, piNBP p P₁ P₂ P₃ (n, x.1) :=
    Finset.sum_congr rfl fun x _ ↦ by dsimp [f]; simp
  rw [hcongr, Finset.sum_attach (Finset.range n) (fun m ↦ piNBP p P₁ P₂ P₃ (n, m)),
    aoiPMFNBP_eq_sum_range]

/-- Unconditional strict positivity $\Pr\{\Delta_{NB}^P = n\} > 0$ for all $n \ge 1$ and all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiPMFNBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < aoiPMFNBP p P₁ P₂ P₃ n := by
  rw [aoiPMFNBP_of_one_le p P₁ P₂ P₃ hn]
  exact add_pos_of_pos_of_nonneg
    (piNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by rw [isValidState2D_iff]; dsimp; omega))
    (Finset.sum_nonneg fun m _ ↦ piNBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (n, m))

/-- Unconditional nonnegativity of `aoiPMFNBP p P₁ P₂ P₃ n` for all $n \in \mathbb{N}$ and all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiPMFNBP_nonneg {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (n : ℕ) : 0 ≤ aoiPMFNBP p P₁ P₂ P₃ n := by
  rcases n with _ | k
  · simp
  · exact (aoiPMFNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 1 ≤ k + 1)).le

/-- Unconditional normalization $\sum_{m=0}^{\infty} \mathrm{aoiPMFNBP}(m + 1) = 1$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$, derived directly from global normalization of `piNBP`. -/
theorem hasSum_aoiPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ aoiPMFNBP p P₁ P₂ P₃ (m + 1)) 1 := by
  have hs := summable_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hrow : ∀ n : ℕ, (∑' m : ℕ, piNBP p P₁ P₂ P₃ (n, m)) = aoiPMFNBP p P₁ P₂ P₃ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦
      piNBP_of_le p P₁ P₂ P₃ (Nat.le_of_not_lt (Finset.mem_range.not.mp hm)),
      aoiPMFNBP_eq_sum_range]
  have hsumm_aoi : Summable (aoiPMFNBP p P₁ P₂ P₃) := hs.prod.congr hrow
  have htot : (∑' n : ℕ, aoiPMFNBP p P₁ P₂ P₃ n) = 1 := by
    rw [← tsum_congr hrow, ← hs.tsum_prod]
    exact (hasSum_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq
  have hhas : HasSum (aoiPMFNBP p P₁ P₂ P₃) 1 := htot ▸ hsumm_aoi.hasSum
  rw [← hasSum_nat_add_iff' 1] at hhas
  simpa using hhas

/-- `tsum` version of `hasSum_aoiPMFNBP`: $\sum_{m=0}^{\infty} \mathrm{aoiPMFNBP}(m + 1) = 1$ for
all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem tsum_aoiPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' m : ℕ, aoiPMFNBP p P₁ P₂ P₃ (m + 1)) = 1 :=
  (hasSum_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-! ### Canonical `PMF ℕ` Carrier and Marginal Bridge -/

/-- Canonical stationary destination-AoI probability mass function `PMF ℕ` for the bufferless
preemptive relay system on $(0, 1)^4$. -/
noncomputable def aoiDistributionNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : PMF ℕ :=
  aoiPMFOfSeries (aoiPMFNBP p P₁ P₂ P₃) (aoiPMFNBP_zero p P₁ P₂ P₃)
    (aoiPMFNBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (hasSum_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `aoiDistributionNBP`. -/
lemma aoiDistributionNBP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      aoiPMFOfSeries (aoiPMFNBP p P₁ P₂ P₃) (aoiPMFNBP_zero p P₁ P₂ P₃)
        (aoiPMFNBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
        (hasSum_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- Pointwise evaluation of `aoiDistributionNBP`. -/
@[simp, grind =]
lemma aoiDistributionNBP_apply {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ n =
      ENNReal.ofReal (aoiPMFNBP p P₁ P₂ P₃ n) := by
  rw [aoiDistributionNBP_def, aoiPMFOfSeries_apply]

/-- Real singleton mass of `(aoiDistributionNBP ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_aoiDistributionNBP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      aoiPMFNBP p P₁ P₂ P₃ n := by
  rw [aoiDistributionNBP_def, toMeasure_aoiPMFOfSeries_real_singleton]

/-- Pushing forward the unique stationary Markov state distribution `stationaryPMFNBP` on `State2D`
along the destination-age projection `s ↦ s.1.1` yields `aoiDistributionNBP` unconditionally across
all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem map_fst_stationaryPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).map (fun s : State2D ↦ s.1.1) =
      aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ := by
  rw [stationaryPMFNBP_def, aoiDistributionNBP_def]
  exact eq_map_pmfOfWeights_of_tsum_ite (fun s : State2D ↦ s.1.1)
    (fun s ↦ (piNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piNBP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (aoiPMFNBP_zero p P₁ P₂ P₃)
    (aoiPMFNBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (hasSum_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (tsum_ite_fst_piNBP p P₁ P₂ P₃)

/-! ### Non-Resonant Closed Form and Cancellation (Theorem 3, Eq. (5); Appendix B) -/

/-- Second geometric-mode weight $\xi$ in the non-resonant closed-form expression for the
stationary AoI distribution $\Delta_{NB}^P$. -/
noncomputable def xiNBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  p * (P₁ + (1 - P₁) * P₂ * P₃) / (1 - P₃) -
    P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
      (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - P₃))

/-- Definitional unfolding of `xiNBP`. -/
lemma xiNBP_def (p P₁ P₂ P₃ : ℝ) :
    xiNBP p P₁ P₂ P₃ =
      p * (P₁ + (1 - P₁) * P₂ * P₃) / (1 - P₃) -
        P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - P₃)) := by rfl

/-- First row-summation coefficient $\eta_1 =
\frac{p(1 - P_1)P_2(1 - \delta)}{\delta - (1 - p P_1)(1 - P_3)}$ in the non-resonant marginalization
of `piNBP`. -/
noncomputable def eta₁NBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) /
    (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))

/-- Definitional unfolding of `eta₁NBP`. -/
lemma eta₁NBP_def (p P₁ P₂ P₃ : ℝ) :
    eta₁NBP p P₁ P₂ P₃ =
      p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) /
        (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) := by rfl

/-- Second row-summation coefficient $\eta_2$ in the non-resonant marginalization of `piNBP`. -/
noncomputable def eta₂NBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (pi21NBP p P₁ P₂ P₃ -
      p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
        (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) /
    ((1 - p * P₁ - delta p P₁ P₂) * (1 - P₃))

/-- Definitional unfolding of `eta₂NBP`. -/
lemma eta₂NBP_def (p P₁ P₂ P₃ : ℝ) :
    eta₂NBP p P₁ P₂ P₃ =
      (pi21NBP p P₁ P₂ P₃ -
          p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) /
        ((1 - p * P₁ - delta p P₁ P₂) * (1 - P₃)) := by rfl

/-- Simplification of the leading geometric-mode coefficient
$(1 - \delta) + \eta_1 = \frac{(1 - p P_1) P_3 (1 - \delta)}{(1 - p P_1) P_3 - p (1 - P_1) P_2}$
when $\delta \ne (1 - p P_1)(1 - P_3)$. -/
lemma one_sub_delta_add_eta₁NBP {p P₁ P₂ P₃ : ℝ}
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (1 - delta p P₁ P₂) + eta₁NBP p P₁ P₂ P₃ =
      (1 - p * P₁) * P₃ * (1 - delta p P₁ P₂) /
        ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) := by
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
      delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
    rw [← eta_def, delta_sub_one_sub_mul]
  rw [hden_eq, eta₁NBP_def]
  rw [delta_def] at hsub ⊢
  field_simp
  ring

/-- When $\eta = p(1 - P_1)P_2 \ne 0$, $1 - P_3 \ne 0$, and $\delta \ne (1 - p P_1)(1 - P_3)$, the
auxiliary row-summation coefficient $\eta_2$ coincides with $\xi$. -/
lemma eta₂NBP_eq_xiNBP {p P₁ P₂ P₃ : ℝ} (heta : eta p P₁ P₂ ≠ 0) (hP₃ : 1 - P₃ ≠ 0)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    eta₂NBP p P₁ P₂ P₃ = xiNBP p P₁ P₂ P₃ := by
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
      delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
    rw [← eta_def, delta_sub_one_sub_mul]
  rw [eta₂NBP_def, xiNBP_def, one_sub_p_mul_sub_delta, hden_eq, sub_div, div_div]
  congr 1
  · rw [div_eq_div_iff (mul_ne_zero heta hP₃) hP₃, pi21NBP_def, eta_def]
    ring
  · rw [div_eq_div_iff (mul_ne_zero hsub (mul_ne_zero heta hP₃)) (mul_ne_zero hsub hP₃), eta_def]
    ring

/-- Compact rational identity
$\xi = -\frac{(1 - (1 - p P_1)(1 - P_3)) \, \eta}{\delta - (1 - p P_1)(1 - P_3)}$ when
$1 - P_3 \ne 0$ and $\delta \ne (1 - p P_1)(1 - P_3)$. -/
lemma xiNBP_eq_neg_one_sub_mul_eta_div {p P₁ P₂ P₃ : ℝ} (hP₃ : 1 - P₃ ≠ 0)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    xiNBP p P₁ P₂ P₃ =
      -(1 - (1 - p * P₁) * (1 - P₃)) * eta p P₁ P₂ /
        (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) := by
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
      delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
    rw [← eta_def, delta_sub_one_sub_mul]
  rw [xiNBP_def, hden_eq, div_sub_div _ _ hP₃ (mul_ne_zero hsub hP₃),
    div_eq_div_iff (mul_ne_zero hP₃ (mul_ne_zero hsub hP₃)) hsub, eta_def, delta_def]
  ring

/-- Core rational identity
$\frac{P_3 \delta}{p(1 - P_1)P_2(1 - P_3)} - 1 =
\frac{(1 - p P_1) P_3 - p(1 - P_1)P_2}{p(1 - P_1)P_2(1 - P_3)}$ from $\delta = (1 - p P_1) - \eta$,
underlying the third-mode cancellation. -/
lemma delta_mul_div_sub_one_eq {p P₁ P₂ P₃ : ℝ} (heta : eta p P₁ P₂ ≠ 0) (hP₃ : 1 - P₃ ≠ 0) :
    P₃ * delta p P₁ P₂ / (p * (1 - P₁) * P₂ * (1 - P₃)) - 1 =
      ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) / (p * (1 - P₁) * P₂ * (1 - P₃)) := by
  have heta' : p * (1 - P₁) * P₂ ≠ 0 := by rwa [← eta_def]
  have hmul : p * (1 - P₁) * P₂ * (1 - P₃) ≠ 0 := mul_ne_zero heta' hP₃
  rw [div_sub_one hmul, div_eq_div_iff hmul hmul, delta_def]
  ring

/-- Factored fractional identity
$\frac{1 - \delta}{(1 - p P_1) P_3 - p(1 - P_1)P_2}
\left(\frac{P_3 \delta}{p(1 - P_1)P_2(1 - P_3)} - 1\right) =
\frac{p(P_1 + (1 - P_1)P_2 P_3)}{p(1 - P_1)P_2(1 - P_3)} + 1$
in the non-resonant regime. -/
lemma one_sub_delta_div_mul_eq {p P₁ P₂ P₃ : ℝ} (heta : eta p P₁ P₂ ≠ 0) (hP₃ : 1 - P₃ ≠ 0)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    ((1 - delta p P₁ P₂) / ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂)) *
        (P₃ * delta p P₁ P₂ / (p * (1 - P₁) * P₂ * (1 - P₃)) - 1) =
      p * (P₁ + (1 - P₁) * P₂ * P₃) / (p * (1 - P₁) * P₂ * (1 - P₃)) + 1 := by
  have hden_ne : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ ≠ 0 := by
    rw [← eta_def, ← delta_sub_one_sub_mul]
    exact sub_ne_zero.mpr hden
  have heta' : p * (1 - P₁) * P₂ ≠ 0 := by rwa [← eta_def]
  have hmul : p * (1 - P₁) * P₂ * (1 - P₃) ≠ 0 := mul_ne_zero heta' hP₃
  rw [delta_mul_div_sub_one_eq heta hP₃, div_mul_div_comm, div_add_one hmul,
    div_eq_div_iff (mul_ne_zero hden_ne hmul) hmul, delta_def]
  ring

/-- Cancellation identity $\eta_1 + \xi + p(1 - P_1)P_2 = 0$ eliminating the
$((1 - P_3)\delta)^{n-1}$ mode in the non-resonant regime. -/
lemma eta₁NBP_add_xiNBP_add_eq_zero {p P₁ P₂ P₃ : ℝ} (hP₃ : 1 - P₃ ≠ 0)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    eta₁NBP p P₁ P₂ P₃ + xiNBP p P₁ P₂ P₃ + p * (1 - P₁) * P₂ = 0 := by
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  rw [xiNBP_eq_neg_one_sub_mul_eta_div hP₃ hden, eta₁NBP_def, eta_def, delta_def]
  rw [delta_def] at hsub
  field_simp
  ring

/-- Cancellation identity $\eta_1 + \eta_2 + p(1 - P_1)P_2 = 0$ in terms of $\eta_1$ and
$\eta_2$. -/
theorem eta₁NBP_add_eta₂NBP_add_eq_zero {p P₁ P₂ P₃ : ℝ} (heta : eta p P₁ P₂ ≠ 0)
    (hP₃ : 1 - P₃ ≠ 0) (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    eta₁NBP p P₁ P₂ P₃ + eta₂NBP p P₁ P₂ P₃ + p * (1 - P₁) * P₂ = 0 := by
  rw [eta₂NBP_eq_xiNBP heta hP₃ hden]
  exact eta₁NBP_add_xiNBP_add_eq_zero hP₃ hden

/-- Non-resonant row-sum identity in terms of $\eta_1$ and $\eta_2$:
$\sum_{m=1}^{n-1} \pi_{(n,m)} = \eta_1 (\delta^{n-1} - \delta_1^{n-1}) +
\eta_2 (((1 - p P_1)(1 - P_3))^{n-1} - \delta_1^{n-1})$ for all $n \ge 1$. -/
theorem sum_piNBP_Ico_eta₂ {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)) =
      eta₁NBP p P₁ P₂ P₃ * ((delta p P₁ P₂) ^ (n - 1) - (delta₁ p P₁ P₂ P₃) ^ (n - 1)) +
        eta₂NBP p P₁ P₂ P₃ *
          (((1 - p * P₁) * (1 - P₃)) ^ (n - 1) - (delta₁ p P₁ P₂ P₃) ^ (n - 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hp1 : 1 - p * P₁ ≠ 0 := ne_of_gt (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)
    have heta : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
    have hP₃_ne : 1 - P₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP₃₁).symm
    have hP₃0 : P₃ ≠ 0 := ne_of_gt hP₃₀
    have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
    have hr1 : delta p P₁ P₂ / (1 - p * P₁) ≠ 1 :=
      ne_of_lt (delta_div_one_sub_p_mul_lt_one hp₀ hp₁ hP₁₁ hP₂₀)
    have hr2 : 1 - P₃ ≠ 1 := by linarith
    let c := p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
      (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))
    have hcongr :
        (∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)) =
          ((pi21NBP p P₁ P₂ P₃ - c) * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2)) *
            (∑ m ∈ Finset.Ico 1 n, (delta p P₁ P₂ / (1 - p * P₁)) ^ (m - 1)) +
          (c * (delta p P₁ P₂) ^ (n - 2)) *
            (∑ m ∈ Finset.Ico 1 n, (1 - P₃) ^ (m - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_Ico.mp hm
      rw [piNBP_pos_right hp1 hden hm'.1 hm'.2]
      dsimp [c]
      ring
    rw [hcongr, sum_geom_Ico_one _ hr1 hn, sum_geom_Ico_one _ hr2 hn]
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ ((1 - p * P₁) * (1 - P₃)), pow_succ (delta p P₁ P₂),
      pow_succ (delta₁ p P₁ P₂ P₃), pow_succ (delta p P₁ P₂ / (1 - p * P₁)),
      pow_succ (1 - P₃)]
    have hmul1 :
        ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) * (delta p P₁ P₂ / (1 - p * P₁)) ^ (n - 2) =
          (delta₁ p P₁ P₂ P₃) ^ (n - 2) := by
      rw [← mul_pow]
      congr 1
      rw [delta₁_def]
      field_simp
    have hmul2 :
        (delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (n - 2) = (delta₁ p P₁ P₂ P₃) ^ (n - 2) := by
      rw [← mul_pow, delta₁_def, mul_comm]
    have hdiv_sub : 1 - delta p P₁ P₂ / (1 - p * P₁) = eta p P₁ P₂ / (1 - p * P₁) := by
      rw [← one_sub_p_mul_sub_delta]
      field_simp
    rw [hdiv_sub, eta₁NBP_def, eta₂NBP_def, one_sub_p_mul_sub_delta]
    dsimp [c]
    have hrew1 :
        (pi21NBP p P₁ P₂ P₃ -
          p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) *
          ((1 - (delta p P₁ P₂ / (1 - p * P₁)) ^ (n - 2) * (delta p P₁ P₂ / (1 - p * P₁))) /
            (eta p P₁ P₂ / (1 - p * P₁))) =
        (pi21NBP p P₁ P₂ P₃ -
          p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) /
          (eta p P₁ P₂ * (1 - P₃)) *
          (((1 - p * P₁) * (1 - P₃)) ^ (n - 2) * ((1 - p * P₁) * (1 - P₃)) -
            (((1 - p * P₁) * (1 - P₃)) ^ (n - 2) *
              (delta p P₁ P₂ / (1 - p * P₁)) ^ (n - 2)) *
              ((1 - P₃) * delta p P₁ P₂)) := by
      field_simp
    have hrew2 :
        p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
          (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) *
          (delta p P₁ P₂) ^ (n - 2) *
          ((1 - (1 - P₃) ^ (n - 2) * (1 - P₃)) / (1 - (1 - P₃))) =
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) /
          (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) *
          ((delta p P₁ P₂) ^ (n - 2) * delta p P₁ P₂ -
            ((delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (n - 2)) *
              ((1 - P₃) * delta p P₁ P₂)) := by
      have h1P3 : 1 - (1 - P₃) = P₃ := by ring
      rw [h1P3]
      field_simp
    rw [hrew1, hrew2, hmul1, hmul2, delta₁_def]
    ring

/-- Non-resonant row-sum identity in terms of $\eta_1$ and $\xi$:
$\sum_{m=1}^{n-1} \pi_{(n,m)} = \eta_1 (\delta^{n-1} - \delta_1^{n-1}) +
\xi (((1 - p P_1)(1 - P_3))^{n-1} - \delta_1^{n-1})$ for all $n \ge 1$. -/
theorem sum_piNBP_Ico {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)) =
      eta₁NBP p P₁ P₂ P₃ * ((delta p P₁ P₂) ^ (n - 1) - (delta₁ p P₁ P₂ P₃) ^ (n - 1)) +
        xiNBP p P₁ P₂ P₃ *
          (((1 - p * P₁) * (1 - P₃)) ^ (n - 1) - (delta₁ p P₁ P₂ P₃) ^ (n - 1)) := by
  have heta : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
  have hP₃_ne : 1 - P₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP₃₁).symm
  rw [sum_piNBP_Ico_eta₂ hp₀ hp₁ hP₁₁ hP₂₀ hP₃₀ hP₃₁ hden hn,
    eta₂NBP_eq_xiNBP heta hP₃_ne hden]

/-- Three-geometric-mode decomposition of `aoiPMFNBP` prior to the cancellation
$\eta_1 + \eta_2 + p(1 - P_1)P_2 = 0$. -/
theorem aoiPMFNBP_eq_three_term {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNBP p P₁ P₂ P₃ n =
      ((1 - delta p P₁ P₂) + eta₁NBP p P₁ P₂ P₃) * (delta p P₁ P₂) ^ (n - 1) +
        eta₂NBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) -
        (eta₁NBP p P₁ P₂ P₃ + eta₂NBP p P₁ P₂ P₃ + p * (1 - P₁) * P₂) *
          ((1 - P₃) * delta p P₁ P₂) ^ (n - 1) := by
  rw [aoiPMFNBP_of_one_le p P₁ P₂ P₃ hn, piNBP_zero p P₁ P₂ P₃ hn,
    sum_piNBP_Ico_eta₂ hp₀ hp₁ hP₁₁ hP₂₀ hP₃₀ hP₃₁ hden hn, delta₁_def]
  ring

/-- Closed-form stationary AoI distribution $\Pr\{\Delta_{NB}^P = n\}$ for all $n \ge 1$ in the
non-resonant regime $\delta \ne (1 - p P_1)(1 - P_3)$. -/
theorem aoiPMFNBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNBP p P₁ P₂ P₃ n =
      ((1 - p * P₁) * P₃ * (1 - delta p P₁ P₂) /
          ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂)) *
        (delta p P₁ P₂) ^ (n - 1) +
      xiNBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) := by
  have heta : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
  have hP₃_ne : 1 - P₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP₃₁).symm
  rw [aoiPMFNBP_eq_three_term hp₀ hp₁ hP₁₁ hP₂₀ hP₃₀ hP₃₁ hden hn,
    one_sub_delta_add_eta₁NBP hden, eta₁NBP_add_eta₂NBP_add_eq_zero heta hP₃_ne hden,
    eta₂NBP_eq_xiNBP heta hP₃_ne hden, zero_mul, sub_zero]

/-- Non-resonant closed-form evaluation directly on the canonical marginal measure
`(aoiDistributionNBP ...).toMeasure` for $n \ge 1$. -/
theorem toMeasure_aoiDistributionNBP_real_singleton_eq {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      ((1 - p * P₁) * P₃ * (1 - delta p P₁ P₂) /
          ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂)) *
        (delta p P₁ P₂) ^ (n - 1) +
      xiNBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) := by
  rw [toMeasure_aoiDistributionNBP_real_singleton,
    aoiPMFNBP_eq hp₀ hp₁ hP₁₁ hP₂₀ hP₃₀ hP₃₁ hden hn]

/-! ### Resonant Closed Forms and Genuine-Carrier Counterexamples -/

/-- Resonant row-sum identity $\sum_{m=1}^{n-1} \pi_{(n,m)}$ on the locus
$\delta = (1 - p P_1)(1 - P_3)$ with $P_3 > 0$, valid for all $n \ge 1$. -/
theorem sum_piNBP_Ico_resonant {p P₁ P₂ P₃ : ℝ} (hP₃₀ : 0 < P₃)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)) =
      p * (1 - P₁) * P₂ *
          (((1 - P₃) * delta p P₁ P₂) ^ (n - 1) - (delta p P₁ P₂) ^ (n - 1)) +
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * ((n - 1 : ℕ) : ℝ) *
          (delta p P₁ P₂) ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hq : 1 - P₃ ≠ 1 := by linarith
    have hP₃_ne : P₃ ≠ 0 := ne_of_gt hP₃₀
    let c := p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂)
    have hcongr :
        (∑ m ∈ Finset.Ico 1 n, piNBP p P₁ P₂ P₃ (n, m)) =
          ((pi21NBP p P₁ P₂ P₃ + c * ((n - 1 : ℕ) : ℝ)) * (delta p P₁ P₂) ^ (n - 2)) *
            (∑ m ∈ Finset.Ico 1 n, (1 - P₃) ^ (m - 1)) -
          (c * (delta p P₁ P₂) ^ (n - 2)) *
            (∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (1 - P₃) ^ (m - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_Ico.mp hm
      rw [piNBP_pos_right_resonant hres hm'.1 hm'.2]
      have hsub_nat : ((n - m - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (m : ℝ) := by
        have h1 : n - m - 1 = (n - 1) - m := by omega
        have h2 : m ≤ n - 1 := by omega
        rw [h1, Nat.cast_sub h2]
      rw [hsub_nat]
      dsimp [c]
      ring
    have hres_eta : p * (1 - P₁) * P₂ * (1 - P₃) = P₃ * delta p P₁ P₂ := by
      have h0 : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) = 0 := sub_eq_zero.mpr hres
      rw [delta_def] at h0 ⊢
      linarith
    have hpi21 : pi21NBP p P₁ P₂ P₃ =
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) -
          p * (1 - P₁) * P₂ * P₃ * delta p P₁ P₂ := by
      have h1 : pi21NBP p P₁ P₂ P₃ - p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) =
          -(p * (1 - P₁) * P₂) * (p * (1 - P₁) * P₂ * (1 - P₃)) := by
        rw [pi21NBP_def, delta_def]
        ring
      rw [hres_eta] at h1
      linarith
    rw [hcongr, sum_geom_Ico_one (1 - P₃) hq hn, sum_mul_geom_Ico_one (1 - P₃) hq hn]
    have h1P3 : 1 - (1 - P₃) = P₃ := by ring
    rw [h1P3]
    dsimp [c]
    rw [hpi21]
    have hexp : n - 1 = (n - 2) + 1 := by omega
    conv_rhs =>
      rw [hexp, pow_succ ((1 - P₃) * delta p P₁ P₂), pow_succ (delta p P₁ P₂),
        mul_pow (1 - P₃) (delta p P₁ P₂)]
    conv_lhs =>
      rw [hexp, pow_succ (1 - P₃)]
    field_simp
    ring

/-- Arithmetico-geometric closed-form stationary AoI distribution
$\Pr\{\Delta_{NB}^P = n\} = p P_1 \delta^{n-1} + p(1 - P_1)P_2(1 - \delta)(n - 1)\delta^{n-2}$
for all $n \ge 1$ on the resonant locus $\delta = (1 - p P_1)(1 - P_3)$ with $P_3 > 0$. -/
theorem aoiPMFNBP_eq_resonant {p P₁ P₂ P₃ : ℝ} (hP₃₀ : 0 < P₃)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFNBP p P₁ P₂ P₃ n =
      p * P₁ * (delta p P₁ P₂) ^ (n - 1) +
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * ((n - 1 : ℕ) : ℝ) *
          (delta p P₁ P₂) ^ (n - 2) := by
  rw [aoiPMFNBP_of_one_le p P₁ P₂ P₃ hn, piNBP_zero p P₁ P₂ P₃ hn,
    sum_piNBP_Ico_resonant hP₃₀ hres hn]
  have h1 : 1 - delta p P₁ P₂ - p * (1 - P₁) * P₂ = p * P₁ := by
    rw [delta_def]
    ring
  linear_combination (delta p P₁ P₂) ^ (n - 1) * h1

/-- Resonant closed-form evaluation directly on `(aoiDistributionNBP ...).toMeasure` for
$n \ge 1$. -/
theorem toMeasure_aoiDistributionNBP_real_singleton_eq_resonant {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) {n : ℕ} (hn : 1 ≤ n) :
    (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      p * P₁ * (delta p P₁ P₂) ^ (n - 1) +
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * ((n - 1 : ℕ) : ℝ) *
          (delta p P₁ P₂) ^ (n - 2) := by
  rw [toMeasure_aoiDistributionNBP_real_singleton, aoiPMFNBP_eq_resonant hP₃₀ hres hn]

/-- Exact resonance identity $\delta = (1 - p P_1)(1 - P_3) = \frac{19}{28}$ at the interior
parameter tuple $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26)$ satisfying
$0 < P_1 < P_3 < P_2 < 1$ and $0 < p < 1$. -/
theorem delta_eq_resonant_nbp :
    delta (4 / 7) (1 / 8) (1 / 2) = (1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26) := by
  rw [delta_def]
  norm_num

/-- At the genuine interior parameter point $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26) \in
(0, 1)^4$ (where $0 < P_1 < P_3 < P_2 < 1$ and $\delta = (1 - p P_1)(1 - P_3)$), no real constants
$A, B$ represent the unique stationary column-one probabilities $\pi_{(n,1)}$ ($n \ge 2$) as a
linear combination $A \delta^{n-2} + B ((1 - p P_1)(1 - P_3))^{n-2}$. -/
theorem not_exists_eq3_geometric_nbp_resonant :
    ¬ ∃ A B : ℝ, ∀ n : ℕ, 2 ≤ n →
      piNBP (4 / 7) (1 / 8) (1 / 2) (7 / 26) (n, 1) =
        A * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 2) +
          B * ((1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26)) ^ (n - 2) := by
  rintro ⟨A, B, hAB⟩
  have h2 := hAB 2 (by decide)
  have h3 := hAB 3 (by decide)
  rw [piNBP_pos_right_resonant delta_eq_resonant_nbp (by decide) (by decide),
    ← delta_eq_resonant_nbp] at h2 h3
  rw [pi21NBP_def, delta_def] at h2 h3
  norm_num at h2 h3
  linarith

/-- At the genuine interior parameter point $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26) \in
(0, 1)^4$, no real constants $A, B$ represent the steady-state AoI distribution
`aoiPMFNBP (4/7) (1/8) (1/2) (7/26) n` ($n \ge 1$) as a linear combination
$A \delta^{n-1} + B ((1 - p P_1)(1 - P_3))^{n-1}$. -/
theorem not_exists_eq5_geometric_nbp_resonant :
    ¬ ∃ A B : ℝ, ∀ n : ℕ, 1 ≤ n →
      aoiPMFNBP (4 / 7) (1 / 8) (1 / 2) (7 / 26) n =
        A * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 1) +
          B * ((1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26)) ^ (n - 1) := by
  rintro ⟨A, B, hAB⟩
  have h1 := hAB 1 (by decide)
  have h2 := hAB 2 (by decide)
  rw [aoiPMFNBP_eq_resonant (by norm_num : (0 : ℝ) < 7 / 26) delta_eq_resonant_nbp (by decide),
    ← delta_eq_resonant_nbp] at h1 h2
  rw [delta_def] at h1 h2
  norm_num at h1 h2
  linarith

/-- Canonical Markov-chain reformulation of `not_exists_eq5_geometric_nbp_resonant`: at
$(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26)$, the first-coordinate marginal of the unique
`kernelNBP`-invariant probability measure `(stationaryPMFNBP ...).toMeasure` on `State2D` does not
admit a two-geometric-term representation $A \delta^{n-1} + B ((1 - p P_1)(1 - P_3))^{n-1}$. -/
theorem not_exists_eq5_geometric_stationaryPMFNBP_resonant :
    ¬ ∃ A B : ℝ, ∀ n : ℕ, 1 ≤ n →
      ((stationaryPMFNBP (by norm_num : (0 : ℝ) < 4 / 7) (by norm_num : (4 / 7 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 7 / 26) (by norm_num : (7 / 26 : ℝ) < 1)).map
        (fun s : State2D ↦ s.1.1)).toMeasure.real {n} =
        A * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 1) +
          B * ((1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26)) ^ (n - 1) := by
  rw [map_fst_stationaryPMFNBP]
  simp only [toMeasure_aoiDistributionNBP_real_singleton]
  exact not_exists_eq5_geometric_nbp_resonant

end Papers.arxiv_2107_01833

end
