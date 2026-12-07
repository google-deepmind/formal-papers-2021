module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.BufferPreempt.Stationary

/-!
# Preemptive Size-1 Buffer Relay Stationary AoI Distribution ($\Delta_B^P$)

This module formalizes the steady-state Age of Information (AoI) marginal distribution
$\Delta_B^P$ of Section IV (Equation (15) and Theorem 9, Equations (21)–(23)) and Appendix E
(Equations (88)–(91)) of `arXiv:2107.01833v2` under standard Lean axioms, for the relay-assisted
status updating system with a size-1 relay buffer and packet preemption at the relay.

## Main declarations

* Unconditional marginal AoI probability mass function (Equation (15)):
  `aoiPMFBP`, `aoiPMFBP_def`, `aoiPMFBP_zero`, `aoiPMFBP_of_one_le`, `aoiPMFBP_one`,
  `tsum_piBP_fiber_eq_aoiPMFBP`, `tsum_ite_fst_piBP`, `aoiPMFBP_pos`, `aoiPMFBP_nonneg`,
  `hasSum_aoiPMFBP`, `tsum_aoiPMFBP`, `hasSum_aoiPMFBP_nat`, `tsum_aoiPMFBP_nat`,
  `aoiPMFBP_le_one`, `aoiPMFBP_lt_one`.
* Canonical `PMF ℕ` carrier and first-coordinate marginal pushforward from `stationaryPMFBP`:
  `aoiDistributionBP`, `aoiDistributionBP_def`, `aoiDistributionBP_apply`,
  `toMeasure_aoiDistributionBP_real_singleton`, `map_fst_stationaryPMFBP`,
  `map_fst_toMeasure_stationaryPMFBP`.
* Partial sums, auxiliary coefficients, unified pole-free form, and non-resonant closed form
  (Theorem 9, Equations (21)–(23); Appendix E, Equations (88)–(91)):
  `sum_piBP_nm0_Ico`, `sum_piBP_nml_inner_Ico`, `sum_sum_piBP_nml_Ico_poleFree`,
  `sum_sum_piBP_nml_Ico`, `c₁BPReg`, `c₁BPReg_def`, `c₁BP`, `c₁BP_def`, `c₁BP_eq_add_c₁BPReg`,
  `c₂BP`, `c₂BP_def`, `aoiPMFBP_eq_poleFree`,
  `toMeasure_aoiDistributionBP_real_singleton_poleFree`,
  `aoiPMFBP_eq`, `toMeasure_aoiDistributionBP_real_singleton_eq`.
* Resonant closed-form expressions and genuine-carrier resonant counterexamples:
  `aoiPMFBP_eq_resonant`, `toMeasure_aoiDistributionBP_real_singleton_eq_resonant`,
  `delta_eq_resonant_bp`, `not_exists_eq21_slope_bp_resonant`,
  `not_exists_eq21_slope_stationaryPMFBP_resonant`.

## Source correspondence

* Section IV, Equation (15): marginalization
  $\Pr\{\Delta_B^P = n\} = \pi_{(n,0,0)} + \sum_{m=1}^{n-1} \pi_{(n,m,0)} +
  \sum_{m=2}^{n-1} \sum_{l=1}^{m-1} \pi_{(n,m,l)}$ of the three-dimensional stationary law onto
  the destination age coordinate, with boundary value $\Pr\{\Delta_B^P = 1\} = p P_1$.
* Section IV, Theorem 9, Equations (21)–(23): five-term closed form for $\Pr\{\Delta_B^P = n\}$
  ($n \ge 1$) and coefficients $c_1, c_2$ in the non-resonant regime
  $\delta \ne (\delta + \eta)(1 - P_3)$.
* Appendix E, Equations (88)–(91): closed-form summation of the single-packet sum
  $\sum_{m=1}^{n-1} \pi_{(n,m,0)}$ and double full-buffer sum
  $\sum_{m=2}^{n-1} \sum_{l=1}^{m-1} \pi_{(n,m,l)}$, cancellation of quadratic $n(n-1)$ terms, and
  assembly of Equation (21) across all $n \ge 1$.

## Formalization Notes

* Theorem 9, Equations (21)–(22) (and Appendix E, Equations (90)–(91)) of `arXiv:2107.01833v2`
  divide by $\delta - (\delta + \eta)(1 - P_3)$, which vanishes on the codimension-one resonant
  locus $\delta = (\delta + \eta)(1 - P_3)$ inside $(0, 1)^4$ (for example at
  $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26)$ satisfying $0 < P_1 < P_3 < P_2 < 1$). Keeping the
  homogeneous convolution sum $\sum_{j=0}^{n-2} \delta^j [(\delta + \eta)(1 - P_3)]^{n-2-j}$
  undivided yields the unified pole-free representation `aoiPMFBP_eq_poleFree` valid across all
  $(p, P_1, P_2, P_3) \in (0, 1)^4$. On the resonant locus, this convolution evaluates to
  $(n - 1)\delta^{n-2}$, shifting the linear $n \delta^{n-1}$ slope from
  $P_3 \widetilde{S} / (1 - P_3)$ to
  $P_3 \widetilde{S} / (1 - P_3) + \eta(1 - \delta) / \delta$ (`aoiPMFBP_eq_resonant`), so no real
  constant $B$ gives the unshifted slope of Equation (21) (`not_exists_eq21_slope_bp_resonant`).
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Unconditional Marginal AoI PMF (Section IV, Equation (15)) -/

/-- Steady-state Age of Information probability mass function $\Pr\{\Delta_B^P = n\}$ on
$\mathbb{N}$ for the size-1 buffer preemptive relay system, defined unconditionally via
marginalization of the three-dimensional stationary distribution `piBP`. -/
noncomputable def aoiPMFBP (p P₁ P₂ P₃ : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    piBP p P₁ P₂ P₃ (n, 0, 0) +
      (∑ m ∈ Finset.Ico 1 n, piBP p P₁ P₂ P₃ (n, m, 0)) +
      (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l))
  else 0

/-- Definitional unfolding of `aoiPMFBP`. -/
lemma aoiPMFBP_def (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    aoiPMFBP p P₁ P₂ P₃ n =
      if 1 ≤ n then
        piBP p P₁ P₂ P₃ (n, 0, 0) +
          (∑ m ∈ Finset.Ico 1 n, piBP p P₁ P₂ P₃ (n, m, 0)) +
          (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l))
      else 0 := by rfl

/-- `aoiPMFBP` vanishes at age $0$. -/
@[simp, grind =]
lemma aoiPMFBP_zero (p P₁ P₂ P₃ : ℝ) : aoiPMFBP p P₁ P₂ P₃ 0 = 0 := by
  simp [aoiPMFBP_def]

/-- Marginal three-part decomposition of `aoiPMFBP p P₁ P₂ P₃ n` when $n \ge 1$. -/
lemma aoiPMFBP_of_one_le (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFBP p P₁ P₂ P₃ n =
      piBP p P₁ P₂ P₃ (n, 0, 0) +
        (∑ m ∈ Finset.Ico 1 n, piBP p P₁ P₂ P₃ (n, m, 0)) +
        (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l)) := by
  simp [aoiPMFBP_def, hn]

/-- Boundary evaluation $\Pr\{\Delta_B^P = 1\} = p P_1$. -/
@[simp, grind =]
theorem aoiPMFBP_one (p P₁ P₂ P₃ : ℝ) : aoiPMFBP p P₁ P₂ P₃ 1 = p * P₁ := by
  rw [aoiPMFBP_def]
  simp [piBP_one_zero_zero]

/-- Summing `piBP` over all relay and buffer coordinate pairs `(m, l) : ℕ × ℕ` at fixed
destination age `n` yields `aoiPMFBP p P₁ P₂ P₃ n`. -/
theorem tsum_piBP_fiber_eq_aoiPMFBP (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    (∑' ml : ℕ × ℕ, piBP p P₁ P₂ P₃ (n, ml.1, ml.2)) = aoiPMFBP p P₁ P₂ P₃ n := by
  rw [tsum_stateSpace3D_fiber (fun _ hs ↦ piBP_of_not_valid p P₁ P₂ P₃ hs) n, aoiPMFBP_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Nat.one_le_iff_ne_zero.mpr hn]

/-- Fiber summation identity on `State3D`: summing `piBP` over all valid states
$s = (i, m, l) \in S_2$ with destination age $i = n$ yields `aoiPMFBP p P₁ P₂ P₃ n`. -/
theorem tsum_ite_fst_piBP (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    (∑' s : State3D, if s.1.1 = n then piBP p P₁ P₂ P₃ s.1 else 0) =
      aoiPMFBP p P₁ P₂ P₃ n := by
  have hcoe :
      (∑' s : State3D, if s.1.1 = n then piBP p P₁ P₂ P₃ s.1 else 0) =
        ∑' s : ℕ × ℕ × ℕ, if s.1 = n then piBP p P₁ P₂ P₃ s else 0 := by
    refine Subtype.val_injective.tsum_eq
      (f := fun s : ℕ × ℕ × ℕ ↦ if s.1 = n then piBP p P₁ P₂ P₃ s else 0) fun s hs ↦ ?_
    by_cases hv : IsValidState3D s
    · exact ⟨⟨s, hv⟩, rfl⟩
    · exfalso; apply hs
      simp [piBP_of_not_valid p P₁ P₂ P₃ hv]
  have hfib :
      (∑' ml : ℕ × ℕ, if (n, ml.1, ml.2).1 = n then piBP p P₁ P₂ P₃ (n, ml.1, ml.2) else 0) =
        ∑' s : ℕ × ℕ × ℕ, if s.1 = n then piBP p P₁ P₂ P₃ s else 0 := by
    have hinj : Function.Injective (fun ml : ℕ × ℕ ↦ (n, ml.1, ml.2)) := by
      rintro ⟨m₁, l₁⟩ ⟨m₂, l₂⟩ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h.2.1, h.2.2]
    refine hinj.tsum_eq
      (f := fun s : ℕ × ℕ × ℕ ↦ if s.1 = n then piBP p P₁ P₂ P₃ s else 0) fun s hs ↦ ?_
    rcases s with ⟨i, m, l⟩
    by_cases hin : i = n
    · subst hin; exact ⟨(m, l), rfl⟩
    · exfalso; apply hs; simp [hin]
  rw [hcoe, ← hfib]
  simpa using tsum_piBP_fiber_eq_aoiPMFBP p P₁ P₂ P₃ n

/-- Unconditional strict positivity $\Pr\{\Delta_B^P = n\} > 0$ for all $n \ge 1$ and all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiPMFBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < aoiPMFBP p P₁ P₂ P₃ n := by
  rw [aoiPMFBP_of_one_le p P₁ P₂ P₃ hn]
  have h0 : 0 < piBP p P₁ P₂ P₃ (n, 0, 0) :=
    piBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by rw [isValidState3D_iff]; dsimp; omega)
  have h1 : 0 ≤ ∑ m ∈ Finset.Ico 1 n, piBP p P₁ P₂ P₃ (n, m, 0) :=
    Finset.sum_nonneg fun m _ ↦ piBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (n, m, 0)
  have h2 : 0 ≤ ∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l) :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦
      piBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (n, m, l)
  linarith

/-- Unconditional nonnegativity of `aoiPMFBP p P₁ P₂ P₃ n` for all $n \in \mathbb{N}$ and all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiPMFBP_nonneg {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (n : ℕ) : 0 ≤ aoiPMFBP p P₁ P₂ P₃ n := by
  rcases n with _ | k
  · simp
  · exact (aoiPMFBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (Nat.succ_pos k)).le

/-- Unshifted global normalization `HasSum (aoiPMFBP p P₁ P₂ P₃) 1` over $\mathbb{N}$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiPMFBP_nat {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (aoiPMFBP p P₁ P₂ P₃) 1 := by
  have hs := summable_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hrow : ∀ n : ℕ, Summable (fun ml : ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (n, ml.1, ml.2)) :=
    fun n ↦ hs.prod_factor n
  have hsumm : Summable (aoiPMFBP p P₁ P₂ P₃) :=
    hs.prod.congr (tsum_piBP_fiber_eq_aoiPMFBP p P₁ P₂ P₃)
  have htot : (∑' n : ℕ, aoiPMFBP p P₁ P₂ P₃ n) = 1 := by
    rw [← tsum_congr (tsum_piBP_fiber_eq_aoiPMFBP p P₁ P₂ P₃), ← hs.tsum_prod' hrow]
    exact tsum_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  exact htot ▸ hsumm.hasSum

/-- Unshifted `tsum` normalization $\sum_{n=0}^{\infty} \mathrm{aoiPMFBP}(n) = 1$ on
$(0, 1)^4$. -/
theorem tsum_aoiPMFBP_nat {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, aoiPMFBP p P₁ P₂ P₃ n) = 1 :=
  (hasSum_aoiPMFBP_nat hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Unconditional normalization $\sum_{m=0}^{\infty} \mathrm{aoiPMFBP}(m + 1) = 1$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ aoiPMFBP p P₁ P₂ P₃ (m + 1)) 1 := by
  have h := hasSum_aoiPMFBP_nat hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h

/-- `tsum` version of `hasSum_aoiPMFBP`: $\sum_{m=0}^{\infty} \mathrm{aoiPMFBP}(m + 1) = 1$ for
all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem tsum_aoiPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' m : ℕ, aoiPMFBP p P₁ P₂ P₃ (m + 1)) = 1 :=
  (hasSum_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Every probability weight `aoiPMFBP p P₁ P₂ P₃ n` is bounded above by $1$ on $(0, 1)^4$. -/
lemma aoiPMFBP_le_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (n : ℕ) : aoiPMFBP p P₁ P₂ P₃ n ≤ 1 :=
  le_hasSum (hasSum_aoiPMFBP_nat hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) n fun m _ ↦
    aoiPMFBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ m

/-- Every probability weight `aoiPMFBP p P₁ P₂ P₃ n` is strictly less than $1$ on $(0, 1)^4$. -/
lemma aoiPMFBP_lt_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (n : ℕ) : aoiPMFBP p P₁ P₂ P₃ n < 1 := by
  rcases n with _ | _ | k
  · simp
  · rw [aoiPMFBP_one]; nlinarith
  · have htail : HasSum (fun m : ℕ ↦ aoiPMFBP p P₁ P₂ P₃ (m + 2)) (1 - p * P₁) := by
      simpa only [Finset.sum_range_one, zero_add, aoiPMFBP_one]
        using (hasSum_nat_add_iff' 1).mpr
          (hasSum_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    have hle : aoiPMFBP p P₁ P₂ P₃ (k + 2) ≤ 1 - p * P₁ :=
      le_hasSum htail k fun m _ ↦
        aoiPMFBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (m + 2)
    nlinarith

/-! ### Canonical `PMF ℕ` Carrier and Marginal Stationary Bridge -/

/-- Canonical stationary destination-AoI probability mass function `PMF ℕ` for the size-1 buffer
preemptive relay system on $(0, 1)^4$. -/
noncomputable def aoiDistributionBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : PMF ℕ :=
  aoiPMFOfSeries (aoiPMFBP p P₁ P₂ P₃) (aoiPMFBP_zero p P₁ P₂ P₃)
    (aoiPMFBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (hasSum_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `aoiDistributionBP`. -/
lemma aoiDistributionBP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      aoiPMFOfSeries (aoiPMFBP p P₁ P₂ P₃) (aoiPMFBP_zero p P₁ P₂ P₃)
        (aoiPMFBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
        (hasSum_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- Pointwise evaluation of `aoiDistributionBP`. -/
@[simp, grind =]
lemma aoiDistributionBP_apply {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ n =
      ENNReal.ofReal (aoiPMFBP p P₁ P₂ P₃ n) := by
  rw [aoiDistributionBP_def, aoiPMFOfSeries_apply]

/-- Real singleton mass of `(aoiDistributionBP ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_aoiDistributionBP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (n : ℕ) :
    (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      aoiPMFBP p P₁ P₂ P₃ n := by
  rw [aoiDistributionBP_def, toMeasure_aoiPMFOfSeries_real_singleton]

/-- Pushing forward the unique stationary Markov state distribution `stationaryPMFBP` on `State3D`
along the destination-age projection `s ↦ s.1.1` yields `aoiDistributionBP` unconditionally across
all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem map_fst_stationaryPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).map (fun s : State3D ↦ s.1.1) =
      aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ := by
  rw [stationaryPMFBP_def, aoiDistributionBP_def]
  exact eq_map_pmfOfWeights_of_tsum_ite (fun s : State3D ↦ s.1.1)
    (fun s ↦ (piBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piBP_state3D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (aoiPMFBP_zero p P₁ P₂ P₃)
    (aoiPMFBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (hasSum_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (tsum_ite_fst_piBP p P₁ P₂ P₃)

/-- Measure-level pushforward identification between `(stationaryPMFBP ...).toMeasure` under the
destination-age projection `fun s : State3D ↦ s.1.1` and `(aoiDistributionBP ...).toMeasure`. -/
theorem map_fst_toMeasure_stationaryPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Measure.map (fun s : State3D ↦ s.1.1)
        (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [PMF.toMeasure_map (fun s : State3D ↦ s.1.1) _ (measurable_of_countable _),
    map_fst_stationaryPMFBP]

/-! ### Partial Sums and Pole-Free / Non-Resonant Closed Forms (Theorem 9 & Appendix E) -/

/-- Regular (pole-free) component of the geometric coefficient $c_1$ for $\Delta_B^P$, equal to
$\frac{\delta P_3[\eta + (\delta + \eta)P_3](1 - S) + (\delta + \eta)P_3 \widetilde{S}}
{\eta(1 - P_3)}$. -/
noncomputable def c₁BPReg (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (delta p P₁ P₂ * P₃ * (eta p P₁ P₂ + (delta p P₁ P₂ + eta p P₁ P₂) * P₃) *
      (1 - sBP p P₁ P₂ P₃) +
    (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * sTildeBP p P₁ P₂ P₃) /
    (eta p P₁ P₂ * (1 - P₃))

/-- Definitional unfolding of `c₁BPReg`. -/
lemma c₁BPReg_def (p P₁ P₂ P₃ : ℝ) :
    c₁BPReg p P₁ P₂ P₃ =
      (delta p P₁ P₂ * P₃ * (eta p P₁ P₂ + (delta p P₁ P₂ + eta p P₁ P₂) * P₃) *
          (1 - sBP p P₁ P₂ P₃) +
        (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * sTildeBP p P₁ P₂ P₃) /
        (eta p P₁ P₂ * (1 - P₃)) := by rfl

/-- Non-resonant geometric coefficient $c_1$ multiplying $[(\delta + \eta)(1 - P_3)]^{n-1}$ in the
closed-form stationary AoI distribution $\Delta_B^P$. -/
noncomputable def c₁BP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (p * P₁ * eta p P₁ P₂ * (1 - P₃) + delta p P₁ P₂ * eta p P₁ P₂ * P₃) /
      ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * (1 - P₃)) +
    (delta p P₁ P₂ * P₃ * (eta p P₁ P₂ + (delta p P₁ P₂ + eta p P₁ P₂) * P₃) *
        (1 - sBP p P₁ P₂ P₃) +
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * sTildeBP p P₁ P₂ P₃) /
      (eta p P₁ P₂ * (1 - P₃))

/-- Definitional unfolding of `c₁BP`. -/
lemma c₁BP_def (p P₁ P₂ P₃ : ℝ) :
    c₁BP p P₁ P₂ P₃ =
      (p * P₁ * eta p P₁ P₂ * (1 - P₃) + delta p P₁ P₂ * eta p P₁ P₂ * P₃) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * (1 - P₃)) +
        (delta p P₁ P₂ * P₃ * (eta p P₁ P₂ + (delta p P₁ P₂ + eta p P₁ P₂) * P₃) *
            (1 - sBP p P₁ P₂ P₃) +
          (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * sTildeBP p P₁ P₂ P₃) /
          (eta p P₁ P₂ * (1 - P₃)) := by rfl

/-- Decomposition of `c₁BP` into its singular non-resonant term and `c₁BPReg`. -/
lemma c₁BP_eq_add_c₁BPReg (p P₁ P₂ P₃ : ℝ) :
    c₁BP p P₁ P₂ P₃ =
      (p * P₁ * eta p P₁ P₂ * (1 - P₃) + delta p P₁ P₂ * eta p P₁ P₂ * P₃) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * (1 - P₃)) +
        c₁BPReg p P₁ P₂ P₃ := by rfl

/-- Geometric coefficient $c_2$ multiplying $[\delta(1 - P_3)]^{n-1}$ in the closed-form
stationary AoI distribution $\Delta_B^P$. -/
noncomputable def c₂BP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  P₃ * (eta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) +
      P₃ * (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) *
        (2 * delta p P₁ P₂ - eta p P₁ P₂)) /
    (eta p P₁ P₂ * (1 - P₃))

/-- Definitional unfolding of `c₂BP`. -/
lemma c₂BP_def (p P₁ P₂ P₃ : ℝ) :
    c₂BP p P₁ P₂ P₃ =
      P₃ * (eta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) +
          P₃ * (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) *
            (2 * delta p P₁ P₂ - eta p P₁ P₂)) /
        (eta p P₁ P₂ * (1 - P₃)) := by rfl

private lemma sum_pow_sub_Ico_eq_range (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, a ^ (n - 1 - m) * b ^ (m - 1)) =
      ∑ j ∈ Finset.range (n - 1), a ^ j * b ^ (n - 2 - j) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · refine (Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hjn : j < n - 1 := Finset.mem_range.mp hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : j₁ < n - 1 := Finset.mem_range.mp hj₁
      have h2 : j₂ < n - 1 := Finset.mem_range.mp hj₂
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨n - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjn : j < n - 1 := Finset.mem_range.mp hj
      rw [show n - 1 - (n - 1 - j) = j by omega,
        show n - 1 - j - 1 = n - 2 - j by omega]

private lemma one_sub_delta_div_add_eta {p P₁ P₂ : ℝ}
    (hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0) :
    1 - delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂) =
      eta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂) := by
  field_simp; ring

private lemma one_sub_add_eta_div_delta {p P₁ P₂ : ℝ} (hδ : delta p P₁ P₂ ≠ 0) :
    1 - (delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂ =
      -eta p P₁ P₂ / delta p P₁ P₂ := by
  field_simp; ring

private lemma delta_add_eta_ne_zero {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := by
  rw [delta_add_eta]
  exact ne_of_gt (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)

private lemma delta_div_add_eta_ne_one {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) :
    delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂) ≠ 1 := by
  rw [delta_add_eta]
  exact ne_of_lt (delta_div_one_sub_p_mul_lt_one hp₀ hp₁ hP₁₁ hP₂₀)

private lemma add_eta_div_delta_ne_one {p P₁ P₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) :
    (delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂ ≠ 1 := by
  intro hEq
  have hmul := (div_eq_iff (ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁))).mp hEq
  linarith [eta_pos hp₀ hP₁₁ hP₂₀]

/-- Closed-form evaluation of the single-packet relay marginal sum
$\sum_{m=1}^{n-1} \pi_{(n,m,0)}$ across all $n \ge 1$ and all $(p, P_1, P_2, P_3) \in (0, 1)^4$
(requiring no non-resonance condition). -/
theorem sum_piBP_nm0_Ico {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Ico 1 n, piBP p P₁ P₂ P₃ (n, m, 0)) =
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) / (delta p P₁ P₂ * P₃) *
          (delta p P₁ P₂) ^ (n - 1) +
        sTildeBP p P₁ P₂ P₃ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ /
            (eta p P₁ P₂ * (1 - P₃)) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) -
        (eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) / (delta p P₁ P₂ * P₃) +
          sTildeBP p P₁ P₂ P₃ * delta p P₁ P₂ * P₃ / (eta p P₁ P₂ * (1 - P₃)) -
          ((eta p P₁ P₂) ^ 2 - (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃) /
            (delta p P₁ P₂ * (1 - P₃))) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) -
        (((eta p P₁ P₂) ^ 2 - (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃) /
            (delta p P₁ P₂ * (1 - P₃)) +
          sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ / (eta p P₁ P₂ * (1 - P₃))) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) -
        (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ *
            (delta p P₁ P₂ * P₃ + eta p P₁ P₂) / (2 * delta p P₁ P₂ * (1 - P₃)) *
          (n : ℝ) * ((n : ℝ) - 1) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) := by
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hη : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
  have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := delta_add_eta_ne_zero hp₀ hp₁ hP₁₁
  have hP₃ : P₃ ≠ 0 := ne_of_gt hP₃₀
  have h1P₃ : 1 - P₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP₃₁).symm
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, sub_self, mul_zero, sub_zero]
    field_simp
    ring
  · have hq1 : 1 - P₃ ≠ 1 := by linarith
    have hu1 := delta_div_add_eta_ne_one hp₀ hp₁ hP₁₁ hP₂₀
    have hcongr :
        (∑ m ∈ Finset.Ico 1 n, piBP p P₁ P₂ P₃ (n, m, 0)) =
          eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 2) *
              (∑ m ∈ Finset.Ico 1 n, (1 - P₃) ^ (m - 1)) -
            (∑ _m ∈ Finset.Ico 1 n, (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2)) -
            (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
              (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
              (∑ m ∈ Finset.Ico 1 n, ((n - m - 1 : ℕ) : ℝ)) +
            sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
              (∑ m ∈ Finset.Ico 1 n,
                (m : ℝ) * (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1)) -
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
              (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
              (∑ m ∈ Finset.Ico 1 n, (m : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      rw [piBP_pos_zero p P₁ P₂ P₃ hm.1 hm.2]
      ring
    rw [hcongr, sum_geom_Ico_one (1 - P₃) hq1 hn, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, sum_sub_Ico_one hn, sum_mul_geom_Ico_one _ hu1 hn, sum_nat_Ico_one hn,
      one_sub_delta_div_add_eta hδη, show 1 - (1 - P₃) = P₃ by ring]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hDk : (delta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδ
    have hQk : (delta p P₁ P₂ + eta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδη
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast
    simp only [div_pow, mul_pow, pow_succ]
    field_simp
    ring

/-- Closed-form evaluation of the inner full-buffer sum $\sum_{l=1}^{m-1} \pi_{(n,m,l)}$ for
$2 \le m < n$ across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem sum_piBP_nml_inner_Ico {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l)) =
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) *
          ((delta p P₁ P₂) ^ (n - 1 - m) *
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (m - 1) -
            (delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (m - 1)) -
        (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) - 1) -
        (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) * ((n - m - 1 : ℕ) : ℝ) *
          (((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) - 1) +
        sTildeBP p P₁ P₂ P₃ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (1 - (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1)) -
        sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          ((m - 1 : ℕ) : ℝ) * (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1) -
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) - 1) +
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
          ((m - 1 : ℕ) : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) := by
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hη : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
  have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := delta_add_eta_ne_zero hp₀ hp₁ hP₁₁
  have hu1 := delta_div_add_eta_ne_one hp₀ hp₁ hP₁₁ hP₂₀
  let A :=
    (eta p P₁ P₂) ^ 2 * (1 - P₃) *
        ((p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 3) *
            (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) ^ (m - 2) -
          eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 3) *
            ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 2) -
          (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * ((n - m - 1 : ℕ) : ℝ) *
            (delta p P₁ P₂ * (1 - P₃)) ^ (n - 3) *
            ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 2)) +
      eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
        ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) -
      delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
        (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
        ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1)
  let B :=
    -eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
        ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
        (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1) +
      delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
        (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2)
  have hcongr :
      (∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l)) =
        A * (∑ l ∈ Finset.Ico 1 m, (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (l - 1)) +
          ∑ _l ∈ Finset.Ico 1 m, B := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    rw [piBP_pos_pos p P₁ P₂ P₃ hl.1 hl.2 hmn]
    dsimp [A, B]
    ring
  rw [hcongr, sum_geom_Ico_one _ hu1 (by omega : 1 ≤ m), Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, one_sub_delta_div_add_eta hδη]
  dsimp [A, B]
  obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = d + m := ⟨n - m, by omega, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hDm : (delta p P₁ P₂) ^ r ≠ 0 := pow_ne_zero r hδ
  have hQm : (delta p P₁ P₂ + eta p P₁ P₂) ^ r ≠ 0 := pow_ne_zero r hδη
  rw [show d + (r + 2) - 3 = (d - 1) + r by omega,
    show d + (r + 2) - 2 = (d - 1) + (r + 1) by omega,
    show d + (r + 2) - 1 - (r + 2) = d - 1 by omega,
    show d + (r + 2) - (r + 2) - 1 = d - 1 by omega,
    show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega,
    pow_add (delta p P₁ P₂) (d - 1) r,
    pow_add (delta p P₁ P₂) (d - 1) (r + 1),
    pow_add (delta p P₁ P₂ * (1 - P₃)) (d - 1) r,
    pow_add (delta p P₁ P₂ * (1 - P₃)) (d - 1) (r + 1),
    pow_add ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) (d - 1) (r + 1)]
  push_cast
  simp only [div_pow, mul_pow, pow_succ]
  field_simp
  ring

/-- Pole-free evaluation of the double full-buffer sum
$\sum_{m=2}^{n-1} \sum_{l=1}^{m-1} \pi_{(n,m,l)}$ for all $n \ge 2$ and all
$(p, P_1, P_2, P_3) \in (0, 1)^4$, keeping the homogeneous convolution sum
$\sum_{j=0}^{n-2} \delta^j [(\delta + \eta)(1 - P_3)]^{n-2-j}$ undivided. -/
theorem sum_sum_piBP_nml_Ico_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃)
    {n : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l)) =
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) *
          ((∑ j ∈ Finset.range (n - 1),
              (delta p P₁ P₂) ^ j * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2 - j)) -
            (delta p P₁ P₂) ^ (n - 2) * (1 - (1 - P₃) ^ (n - 1)) / P₃) -
        (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / eta p P₁ P₂ *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (n - 1) -
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ - ((n : ℝ) - 2)) -
        (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (-((n : ℝ) - 2) * ((delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂) +
            (delta p P₁ P₂) ^ 2 / (eta p P₁ P₂) ^ 2 *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (n - 1) -
            delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) / (eta p P₁ P₂) ^ 2 -
            ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) +
        sTildeBP p P₁ P₂ P₃ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (((n : ℝ) - 2) - delta p P₁ P₂ / eta p P₁ P₂ +
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (n - 1)) -
        sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) / (eta p P₁ P₂) ^ 2 -
            (delta p P₁ P₂ + eta p P₁ P₂) ^ 2 / (eta p P₁ P₂) ^ 2 *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (n - 1) -
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ * ((n : ℝ) - 2) *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (n - 1)) -
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / eta p P₁ P₂ *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (n - 1) -
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ - ((n : ℝ) - 2)) +
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
          (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) := by
  have hn1 : 1 ≤ n := by omega
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hη : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
  have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := delta_add_eta_ne_zero hp₀ hp₁ hP₁₁
  have hP₃ : P₃ ≠ 0 := ne_of_gt hP₃₀
  have hq1 : 1 - P₃ ≠ 1 := by linarith
  have hu1 := delta_div_add_eta_ne_one hp₀ hp₁ hP₁₁ hP₂₀
  have hv1 := add_eta_div_delta_ne_one hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁
  let g : ℕ → ℝ := fun m ↦
    eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) *
        ((delta p P₁ P₂) ^ (n - 1 - m) *
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (m - 1) -
          (delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (m - 1)) -
      (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
        (((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) - 1) -
      (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
        (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) * ((n - m - 1 : ℕ) : ℝ) *
        (((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) - 1) +
      sTildeBP p P₁ P₂ P₃ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ *
        ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
        (1 - (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1)) -
      sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
        ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
        ((m - 1 : ℕ) : ℝ) * (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1) -
      (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
        (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
        (((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) - 1) +
      (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
        ((m - 1 : ℕ) : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2)
  have hinner :
      (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l)) =
        ∑ m ∈ Finset.Ico 2 n, g m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    exact sum_piBP_nml_inner_Ico hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hm.1 hm.2
  have hg1 : g 1 = 0 := by
    dsimp [g]
    rw [show n - 1 - 1 = n - 2 by omega]
    simp only [pow_zero, mul_one, sub_self, mul_zero, Nat.cast_zero, zero_mul, add_zero]
  have hext : (∑ m ∈ Finset.Ico 2 n, g m) = ∑ m ∈ Finset.Ico 1 n, g m := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n), hg1, zero_add]
  have hsub_term :
      (∑ m ∈ Finset.Ico 1 n,
          (m - 1 : ℕ) * (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1)) =
        ∑ m ∈ Finset.Ico 2 n,
          ((m - 1 : ℕ) : ℝ) * (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n)]
    simp
  have hdecomp :
      (∑ m ∈ Finset.Ico 1 n, g m) =
        eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) *
            ((∑ m ∈ Finset.Ico 1 n,
                (delta p P₁ P₂) ^ (n - 1 - m) *
                  ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (m - 1)) -
              (delta p P₁ P₂) ^ (n - 2) * (∑ m ∈ Finset.Ico 1 n, (1 - P₃) ^ (m - 1))) -
          ((eta p P₁ P₂) ^ 2 +
              (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2) *
            (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
            ((∑ m ∈ Finset.Ico 1 n, ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1)) -
              ∑ _m ∈ Finset.Ico 1 n, (1 : ℝ)) -
          (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
            (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
            (((n - 1 : ℕ) : ℝ) *
                (∑ m ∈ Finset.Ico 1 n,
                  ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1)) -
              (∑ m ∈ Finset.Ico 1 n,
                (m : ℝ) * ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1)) -
              ∑ m ∈ Finset.Ico 1 n, ((n - m - 1 : ℕ) : ℝ)) +
          sTildeBP p P₁ P₂ P₃ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ *
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
            ((∑ _m ∈ Finset.Ico 1 n, (1 : ℝ)) -
              ∑ m ∈ Finset.Ico 1 n, (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1)) -
          sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
            (∑ m ∈ Finset.Ico 1 n,
              ((m - 1 : ℕ) : ℝ) * (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1)) +
          (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
            (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
            ((∑ m ∈ Finset.Ico 1 n, (m : ℝ)) - ∑ _m ∈ Finset.Ico 1 n, (1 : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hnm_cast : ((n - m - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (m : ℝ) := by
      have h1 : n - m - 1 + m = n - 1 := by omega
      have h2 : ((n - m - 1 + m : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := congrArg Nat.cast h1
      push_cast at h2; linarith
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have h1 : m - 1 + 1 = m := by omega
      have h2 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := congrArg Nat.cast h1
      push_cast at h2; linarith
    dsimp [g]
    linear_combination
      -(1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) * hnm_cast +
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) * hm1_cast
  rw [hinner, hext, hdecomp, sum_pow_sub_Ico_eq_range _ _ hn1,
    sum_geom_Ico_one (1 - P₃) hq1 hn1, sum_geom_Ico_one _ hv1 hn1,
    sum_mul_geom_Ico_one _ hv1 hn1, sum_sub_Ico_one hn1,
    sum_geom_Ico_one _ hu1 hn1, hsub_term, sum_sub_one_mul_geom_Ico_two _ hu1 hn,
    sum_nat_Ico_one hn1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    one_sub_delta_div_add_eta hδη, one_sub_add_eta_div_delta hδ, show 1 - (1 - P₃) = P₃ by ring]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hDk : (delta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδ
  have hQk : (delta p P₁ P₂ + eta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδη
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  push_cast
  simp only [div_pow, mul_pow, pow_succ]
  field_simp
  ring

/-- Non-resonant closed-form evaluation of the double full-buffer sum
$\sum_{m=2}^{n-1} \sum_{l=1}^{m-1} \pi_{(n,m,l)}$ for all $n \ge 2$ when
$\delta \ne (\delta + \eta)(1 - P_3)$. -/
theorem sum_sum_piBP_nml_Ico {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    {n : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, piBP p P₁ P₂ P₃ (n, m, l)) =
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 2) *
          (eta p P₁ P₂ * (1 - P₃) /
              ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * P₃) -
            delta p P₁ P₂ / (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
              (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) ^ (n - 1) +
            (1 - P₃) ^ (n - 1) / P₃) -
        (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / eta p P₁ P₂ *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (n - 1) -
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ - ((n : ℝ) - 2)) -
        (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (-((n : ℝ) - 2) * ((delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂) +
            (delta p P₁ P₂) ^ 2 / (eta p P₁ P₂) ^ 2 *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (n - 1) -
            delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) / (eta p P₁ P₂) ^ 2 -
            ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) +
        sTildeBP p P₁ P₂ P₃ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (((n : ℝ) - 2) - delta p P₁ P₂ / eta p P₁ P₂ +
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (n - 1)) -
        sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) / (eta p P₁ P₂) ^ 2 -
            (delta p P₁ P₂ + eta p P₁ P₂) ^ 2 / (eta p P₁ P₂) ^ 2 *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (n - 1) -
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ * ((n : ℝ) - 2) *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (n - 1)) -
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / eta p P₁ P₂ *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (n - 1) -
            (delta p P₁ P₂ + eta p P₁ P₂) / eta p P₁ P₂ - ((n : ℝ) - 2)) +
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 *
          (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) := by
  rw [sum_sum_piBP_nml_Ico_poleFree hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hn]
  have hconv :
      (∑ j ∈ Finset.range (n - 1),
          (delta p P₁ P₂) ^ j * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2 - j)) =
        ((delta p P₁ P₂) ^ (n - 1) -
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1)) /
          (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) := by
    simpa only [Nat.sub_sub] using
      sum_pow_mul_pow_range (delta p P₁ P₂)
        ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) hden (n - 1)
  rw [hconv]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hDk : (delta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδ
  have hP₃ : P₃ ≠ 0 := ne_of_gt hP₃₀
  have hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 :=
    sub_ne_zero.mpr hden
  have hfirst :
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) *
          (((delta p P₁ P₂) ^ (k + 2 - 1) -
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (k + 2 - 1)) /
            (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) -
            (delta p P₁ P₂) ^ (k + 2 - 2) * (1 - (1 - P₃) ^ (k + 2 - 1)) / P₃) =
        eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (k + 2 - 2) *
          (eta p P₁ P₂ * (1 - P₃) /
              ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * P₃) -
            delta p P₁ P₂ / (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
              (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) ^ (k + 2 - 1) +
            (1 - P₃) ^ (k + 2 - 1) / P₃) := by
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    simp only [div_pow, mul_pow, pow_succ]
    field_simp
    ring
  rw [hfirst]

/-- Unified pole-free closed-form expression for `aoiPMFBP p P₁ P₂ P₃ n` valid across all
$n \ge 1$ and all $(p, P_1, P_2, P_3) \in (0, 1)^4$ (both non-resonant and resonant). -/
theorem aoiPMFBP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFBP p P₁ P₂ P₃ n =
      (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 1) +
        eta p P₁ P₂ * (1 - delta p P₁ P₂) *
          (∑ j ∈ Finset.range (n - 1),
            (delta p P₁ P₂) ^ j * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2 - j)) -
        (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) +
        c₂BP p P₁ P₂ P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) * (n : ℝ) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) := by
  have hη : eta p P₁ P₂ ≠ 0 := ne_of_gt (eta_pos hp₀ hP₁₁ hP₂₀)
  have h1P₃ : 1 - P₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP₃₁).symm
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [aoiPMFBP_one, c₁BPReg_def, c₂BP_def, sTildeBP_def, one_sub_delta]
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, mul_one,
      Nat.cast_one, add_zero]
    field_simp
    ring
  · rw [aoiPMFBP_of_one_le p P₁ P₂ P₃ hn, piBP_zero_zero p P₁ P₂ P₃ hn,
      sum_piBP_nm0_Ico hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hn,
      sum_sum_piBP_nml_Ico_poleFree hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hn2,
      c₁BPReg_def, c₂BP_def, sTildeBP_def, one_sub_delta]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
    have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 :=
      ne_of_gt (add_pos (delta_pos hp₀ hp₁ hP₁₁ hP₂₁) (eta_pos hp₀ hP₁₁ hP₂₀))
    have hP₃ : P₃ ≠ 0 := ne_of_gt hP₃₀
    have hDk : (delta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδ
    have hQk : (delta p P₁ P₂ + eta p P₁ P₂) ^ k ≠ 0 := pow_ne_zero k hδη
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast
    simp only [div_pow, mul_pow, pow_succ]
    field_simp
    ring

/-- Unified pole-free closed-form evaluation directly on `(aoiDistributionBP ...).toMeasure` for
all $n \ge 1$ and all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem toMeasure_aoiDistributionBP_real_singleton_poleFree {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 1) +
        eta p P₁ P₂ * (1 - delta p P₁ P₂) *
          (∑ j ∈ Finset.range (n - 1),
            (delta p P₁ P₂) ^ j * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2 - j)) -
        (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) +
        c₂BP p P₁ P₂ P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) * (n : ℝ) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) := by
  rw [toMeasure_aoiDistributionBP_real_singleton,
    aoiPMFBP_eq_poleFree hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hn]

/-- Closed-form stationary AoI distribution $\Pr\{\Delta_B^P = n\}$ for all $n \ge 1$ in the
non-resonant regime $\delta \ne (\delta + \eta)(1 - P_3)$. -/
theorem aoiPMFBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFBP p P₁ P₂ P₃ n =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
          (delta p P₁ P₂) ^ (n - 1) -
        c₁BP p P₁ P₂ P₃ * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) +
        c₂BP p P₁ P₂ P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) * (n : ℝ) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) := by
  rw [aoiPMFBP_eq_poleFree hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hn]
  have hconv :
      (∑ j ∈ Finset.range (n - 1),
          (delta p P₁ P₂) ^ j * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2 - j)) =
        ((delta p P₁ P₂) ^ (n - 1) -
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1)) /
          (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) := by
    simpa only [Nat.sub_sub] using
      sum_pow_mul_pow_range (delta p P₁ P₂)
        ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) hden (n - 1)
  have hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 :=
    sub_ne_zero.mpr hden
  have h1P₃ : 1 - P₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP₃₁).symm
  rw [hconv, c₁BP_eq_add_c₁BPReg, one_sub_delta]
  field_simp
  ring

/-- Non-resonant closed-form evaluation directly on the canonical marginal measure
`(aoiDistributionBP ...).toMeasure` for $n \ge 1$. -/
theorem toMeasure_aoiDistributionBP_real_singleton_eq {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    {n : ℕ} (hn : 1 ≤ n) :
    (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
          (delta p P₁ P₂) ^ (n - 1) -
        c₁BP p P₁ P₂ P₃ * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) +
        c₂BP p P₁ P₂ P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) * (n : ℝ) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) := by
  rw [toMeasure_aoiDistributionBP_real_singleton,
    aoiPMFBP_eq hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden hn]

/-! ### Resonant Closed Form and Genuine-Carrier Counterexamples -/

/-- Closed-form stationary AoI distribution $\Pr\{\Delta_B^P = n\}$ for all $n \ge 1$ on the
resonant locus $\delta = (\delta + \eta)(1 - P_3)$, exhibiting the shifted linear slope
$P_3 \widetilde{S} / (1 - P_3) + \eta(1 - \delta) / \delta$ multiplying $n \delta^{n-1}$. -/
theorem aoiPMFBP_eq_resonant {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hres : delta p P₁ P₂ = (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    {n : ℕ} (hn : 1 ≤ n) :
    aoiPMFBP p P₁ P₂ P₃ n =
      (1 - delta p P₁ P₂ - eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂ -
          (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃)) *
          (delta p P₁ P₂) ^ (n - 1) +
        c₂BP p P₁ P₂ P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) +
            eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂) *
          (n : ℝ) * (delta p P₁ P₂) ^ (n - 1) := by
  rw [aoiPMFBP_eq_poleFree hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hn, ← hres]
  have hconv :
      (∑ j ∈ Finset.range (n - 1),
          (delta p P₁ P₂) ^ j * (delta p P₁ P₂) ^ (n - 2 - j)) =
        ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ (n - 2) := by
    simpa only [Nat.sub_sub] using sum_pow_mul_pow_range_eq (delta p P₁ P₂) (n - 1)
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hpow :
      ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ (n - 2) =
        (((n : ℝ) - 1) / delta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]
      push_cast
      field_simp
      ring
  rw [hconv, hpow]
  ring

/-- Resonant closed-form evaluation directly on `(aoiDistributionBP ...).toMeasure` for
$n \ge 1$. -/
theorem toMeasure_aoiDistributionBP_real_singleton_eq_resonant {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hres : delta p P₁ P₂ = (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    {n : ℕ} (hn : 1 ≤ n) :
    (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {n} =
      (1 - delta p P₁ P₂ - eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂ -
          (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃)) *
          (delta p P₁ P₂) ^ (n - 1) +
        c₂BP p P₁ P₂ P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃) *
          (n : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) +
        (P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) +
            eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂) *
          (n : ℝ) * (delta p P₁ P₂) ^ (n - 1) := by
  rw [toMeasure_aoiDistributionBP_real_singleton,
    aoiPMFBP_eq_resonant hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hres hn]

/-- Exact resonance identity $\delta = (\delta + \eta)(1 - P_3) = \frac{19}{28}$ at the interior
parameter tuple $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26)$ satisfying
$0 < P_1 < P_3 < P_2 < 1$ and $0 < p < 1$. -/
theorem delta_eq_resonant_bp :
    delta (4 / 7) (1 / 8) (1 / 2) =
      (delta (4 / 7) (1 / 8) (1 / 2) + eta (4 / 7) (1 / 8) (1 / 2)) * (1 - 7 / 26) := by
  rw [delta_def, eta_def]
  norm_num

/-- At the genuine interior parameter point $(p, P_1, P_2, P_3) = (4/7, 1/8, 1/2, 7/26) \in
(0, 1)^4$ (where $0 < P_1 < P_3 < P_2 < 1$ and $\delta = (\delta + \eta)(1 - P_3) = 19/28$), no
real constant $B$ represents `aoiPMFBP (4/7) (1/8) (1/2) (7/26) n` ($n \ge 1$) with the unshifted
$n [(\delta + \eta)(1 - P_3)]^{n-1}$ slope $P_3 \widetilde{S} / (1 - P_3)$. -/
theorem not_exists_eq21_slope_bp_resonant :
    ¬ ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      aoiPMFBP (4 / 7) (1 / 8) (1 / 2) (7 / 26) n =
        B * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 1) +
          c₂BP (4 / 7) (1 / 8) (1 / 2) (7 / 26) *
            (delta (4 / 7) (1 / 8) (1 / 2) * (1 - 7 / 26)) ^ (n - 1) +
          (1 - sBP (4 / 7) (1 / 8) (1 / 2) (7 / 26)) *
            (delta (4 / 7) (1 / 8) (1 / 2) + eta (4 / 7) (1 / 8) (1 / 2)) *
            (7 / 26 : ℝ) ^ 2 / (1 - 7 / 26) * (n : ℝ) *
            (delta (4 / 7) (1 / 8) (1 / 2) * (1 - 7 / 26)) ^ (n - 1) +
          (7 / 26 : ℝ) * sTildeBP (4 / 7) (1 / 8) (1 / 2) (7 / 26) / (1 - 7 / 26) *
            (n : ℝ) *
            ((delta (4 / 7) (1 / 8) (1 / 2) + eta (4 / 7) (1 / 8) (1 / 2)) *
              (1 - 7 / 26)) ^ (n - 1) := by
  rintro ⟨B, hB⟩
  have h1 := hB 1 (by decide)
  have h2 := hB 2 (by decide)
  have hr1 := aoiPMFBP_eq_resonant (by norm_num : (0 : ℝ) < 4 / 7)
    (by norm_num : (4 / 7 : ℝ) < 1) (by norm_num : (1 / 8 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 7 / 26) (by norm_num : (7 / 26 : ℝ) < 1)
    delta_eq_resonant_bp (by decide : 1 ≤ 1)
  have hr2 := aoiPMFBP_eq_resonant (by norm_num : (0 : ℝ) < 4 / 7)
    (by norm_num : (4 / 7 : ℝ) < 1) (by norm_num : (1 / 8 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 7 / 26) (by norm_num : (7 / 26 : ℝ) < 1)
    delta_eq_resonant_bp (by decide : 1 ≤ 2)
  rw [← delta_eq_resonant_bp, hr1] at h1
  rw [← delta_eq_resonant_bp, hr2] at h2
  have hd1 :
      B - (1 - delta (4 / 7) (1 / 8) (1 / 2) -
          eta (4 / 7) (1 / 8) (1 / 2) * (1 - delta (4 / 7) (1 / 8) (1 / 2)) /
            delta (4 / 7) (1 / 8) (1 / 2) -
          (eta (4 / 7) (1 / 8) (1 / 2) / (1 - 7 / 26) +
            c₁BPReg (4 / 7) (1 / 8) (1 / 2) (7 / 26))) =
        eta (4 / 7) (1 / 8) (1 / 2) * (1 - delta (4 / 7) (1 / 8) (1 / 2)) /
          delta (4 / 7) (1 / 8) (1 / 2) := by
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one] at h1
    linarith
  have hd2 :
      (B - (1 - delta (4 / 7) (1 / 8) (1 / 2) -
          eta (4 / 7) (1 / 8) (1 / 2) * (1 - delta (4 / 7) (1 / 8) (1 / 2)) /
            delta (4 / 7) (1 / 8) (1 / 2) -
          (eta (4 / 7) (1 / 8) (1 / 2) / (1 - 7 / 26) +
            c₁BPReg (4 / 7) (1 / 8) (1 / 2) (7 / 26)))) *
        delta (4 / 7) (1 / 8) (1 / 2) =
        2 * (eta (4 / 7) (1 / 8) (1 / 2) * (1 - delta (4 / 7) (1 / 8) (1 / 2)) /
          delta (4 / 7) (1 / 8) (1 / 2)) * delta (4 / 7) (1 / 8) (1 / 2) := by
    simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at h2
    linarith
  rw [hd1] at hd2
  rw [delta_def, eta_def] at hd2
  norm_num at hd2

/-- Canonical Markov-chain reformulation of `not_exists_eq21_slope_bp_resonant` on the
first-coordinate marginal of `(stationaryPMFBP ...).toMeasure` at $(4/7, 1/8, 1/2, 7/26)$. -/
theorem not_exists_eq21_slope_stationaryPMFBP_resonant :
    ¬ ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      ((stationaryPMFBP (by norm_num : (0 : ℝ) < 4 / 7) (by norm_num : (4 / 7 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 7 / 26) (by norm_num : (7 / 26 : ℝ) < 1)).map
        (fun s : State3D ↦ s.1.1)).toMeasure.real {n} =
        B * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 1) +
          c₂BP (4 / 7) (1 / 8) (1 / 2) (7 / 26) *
            (delta (4 / 7) (1 / 8) (1 / 2) * (1 - 7 / 26)) ^ (n - 1) +
          (1 - sBP (4 / 7) (1 / 8) (1 / 2) (7 / 26)) *
            (delta (4 / 7) (1 / 8) (1 / 2) + eta (4 / 7) (1 / 8) (1 / 2)) *
            (7 / 26 : ℝ) ^ 2 / (1 - 7 / 26) * (n : ℝ) *
            (delta (4 / 7) (1 / 8) (1 / 2) * (1 - 7 / 26)) ^ (n - 1) +
          (7 / 26 : ℝ) * sTildeBP (4 / 7) (1 / 8) (1 / 2) (7 / 26) / (1 - 7 / 26) *
            (n : ℝ) *
            ((delta (4 / 7) (1 / 8) (1 / 2) + eta (4 / 7) (1 / 8) (1 / 2)) *
              (1 - 7 / 26)) ^ (n - 1) := by
  rw [map_fst_stationaryPMFBP]
  simp only [toMeasure_aoiDistributionBP_real_singleton]
  exact not_exists_eq21_slope_bp_resonant

end Papers.arxiv_2107_01833

end
