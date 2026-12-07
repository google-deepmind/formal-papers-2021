module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingqing Wu, Xiaobo Zhou, Robert Schober,
   "IRS-Assisted Wireless Powered NOMA: Do We Really Need Different Phase Shifts in DL and UL?",
   arXiv:2102.08739 (v4), https://arxiv.org/abs/2102.08739. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08739.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IRS-Assisted Wireless Powered NOMA: Static Phase-Shift Sufficiency (Proposition 1)

Formalization of Section III-A (`Do We Need Different Phase Shifts in DL and UL?`, equations
`(5)`--`(6)` and Proposition 1) of Qingqing Wu, Xiaobo Zhou, and Robert Schober, *IRS-Assisted
Wireless Powered NOMA: Do We Really Need Different Phase Shifts in DL and UL?*
(arXiv:2102.08739v4), in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2102.08739».optimalPower` and
  `Papers.«arxiv-2102.08739».energyCausality_eq_of_isOptimalP1`: transmit power achieving equality
  in the energy causality constraint `(4a)` and proof that `(4a)` is active at any optimum of
  `(P1)` whenever `0 < τ₁` and the uplink effective channel is nonzero.
- `Papers.«arxiv-2102.08739».bilinearChannelGain` and
  `Papers.«arxiv-2102.08739».quarticChannelGain`: reduced bilinear objective `(5)` and its
  single-vector quartic specialization `(6)`.
- `Papers.«arxiv-2102.08739».bilinearChannelGain_le_sqrt_mul_quarticChannelGain` and
  `Papers.«arxiv-2102.08739».exists_maximizer_quarticChannelGain`: Cauchy--Schwarz upper bound
  and compactness-based existence of a unit-modulus quartic maximizer.
- `Papers.«arxiv-2102.08739».IsStaticP1Feasible`,
  `Papers.«arxiv-2102.08739».staticP1Objective`,
  `Papers.«arxiv-2102.08739».staticP1OptimalVal`,
  `Papers.«arxiv-2102.08739».IsOptimalStaticP1`, and
  `Papers.«arxiv-2102.08739».exists_isOptimalStaticP1`: static-phase problem `(6)` with identical
  downlink and uplink IRS phase-shift vector $\bm{v}_0 = \bm{v}_1$ and global maximizer existence.
- `Papers.«arxiv-2102.08739».exists_equalPhase_feasible_ge_of_isP1Feasible`,
  `Papers.«arxiv-2102.08739».staticP1OptimalVal_eq_p1OptimalVal`,
  `Papers.«arxiv-2102.08739».isOptimalP1_of_isOptimalStaticP1`, and
  `Papers.«arxiv-2102.08739».exists_isOptimalP1_equalPhase`: Proposition 1 establishing that
  static passive beamforming achieves the exact global optimum of `(P1)` and that an equal-phase
  global maximizer exists.
- `Papers.«arxiv-2102.08739».exists_distinct_optimal_phases_of_zero_direct` and
  `Papers.«arxiv-2102.08739».exists_distinct_optimal_phases_P1_witness`: clarification and
  unconditional non-degenerate witness showing that optimal phase-shift vectors of `(P1)` need not
  be literally unique when direct channels vanish, clarifying the literal uniqueness phrasing of
  Proposition 1.

## Source correspondence

Corresponds to Section III-A (`Do We Need Different Phase Shifts in DL and UL?`, lines 330--365)
of `IRS_WPCN_NOMA2_two_column_arXive.tex` (`arXiv:2102.08739v4`):
- Energy-causality elimination and eq. `(5)` (`\label{sub:probm20}`): `optimalPower`,
  `isP1Feasible_optimalPower`, `sumThroughput_le_optimalPower`,
  `energyCausality_eq_of_isOptimalP1`, `weightCoeff`, `bilinearChannelGain`.
- Cauchy--Schwarz bound and Proposition 1:
  `bilinearChannelGain_le_sqrt_mul_quarticChannelGain`,
  `exists_maximizer_quarticChannelGain`, `exists_equalPhase_feasible_ge_of_isP1Feasible`,
  `staticP1OptimalVal_eq_p1OptimalVal`, `isOptimalP1_of_isOptimalStaticP1`,
  `exists_isOptimalP1_equalPhase`.
- Static-phase reduced problem `(6)` (`\label{probm20}`): `IsStaticP1Feasible`,
  `staticP1Objective`, `staticP1ValueSet`, `staticP1OptimalVal`, `IsOptimalStaticP1`,
  `exists_isOptimalStaticP1`.

## Formalization notes

- **Lines 331--333 (Proposition 1 uniqueness vs. sufficiency)**: Proposition 1 states
  $\bm{v}_0^{\star} = \bm{v}_1^{\star}$ for optimal phase-shift vectors of `(P1)`, whereas the
  proof (lines 346--351) constructs a common maximizer $\bm{w}$ attaining the Cauchy--Schwarz
  upper bound with $\bm{v}_0^{\star} = \bm{v}_1^{\star} = \bm{w}$. When the direct channels
  vanish ($\bm{h}_d = 0$), negating $\bm{v}_1^{\star}$ preserves all channel magnitudes, so
  $(\bm{v}_0^{\star}, -\bm{v}_1^{\star})$ is also globally optimal
  (`exists_distinct_optimal_phases_of_zero_direct`, `exists_distinct_optimal_phases_P1_witness`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2102_08739

/-! ### Elimination of Transmit Power via Active Energy Causality -/

/-- Transmit power vector attaining equality in the energy causality constraint `(4a)` when
`0 < τ₁`, and `0` when `τ₁ = 0`. -/
noncomputable def optimalPower {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : Fin K → ℝ :=
  fun k ↦ if τ₁ = 0 then 0 else
    (η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) / τ₁

lemma optimalPower_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    optimalPower g hr hd η PA τ₀ τ₁ v₀ =
      fun k ↦ if τ₁ = 0 then 0 else
        (η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) / τ₁ := rfl

@[simp]
lemma optimalPower_apply_of_ne_zero {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA τ₀ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (v₀ : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    optimalPower g hr hd η PA τ₀ τ₁ v₀ k =
      (η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) / τ₁ := by
  simp [optimalPower_def, hτ₁]

/-- Replacing `p` by `optimalPower` preserves feasibility in `(P1)` whenever system parameters
are nonnegative. -/
theorem isP1Feasible_optimalPower {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hsumT : τ₀ + τ₁ ≤ Tmax)
    (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hv₀ : IsUnitPhase v₀) (hv₁ : IsUnitPhase v₁) :
    IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ (optimalPower g hr hd η PA τ₀ τ₁ v₀) v₀ v₁ := by
  rw [isP1Feasible_iff]
  refine ⟨fun k ↦ ?_, hsumT, hτ₀, hτ₁, fun k ↦ ?_, hv₀, hv₁⟩
  · by_cases h : τ₁ = 0
    · simp only [optimalPower_def, h, ↓reduceIte, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hη k) hPA) (sq_nonneg _)) hτ₀
    · rw [optimalPower_apply_of_ne_zero g hr hd η PA τ₀ h v₀ k, div_mul_cancel₀ _ h]
  · by_cases h : τ₁ = 0
    · simp only [optimalPower_def, h, ↓reduceIte, le_rfl]
    · rw [optimalPower_apply_of_ne_zero g hr hd η PA τ₀ h v₀ k]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hη k) hPA) (sq_nonneg _)) hτ₀) hτ₁

/-- Every feasible tuple in `(P1)` has sum throughput bounded above by that achieved with
`optimalPower`. -/
theorem sumThroughput_le_optimalPower {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hσ : 0 < σSq) {p : Fin K → ℝ}
    {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hfeas : IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁) :
    sumThroughput g hr hd σSq τ₁ p v₁ ≤
      sumThroughput g hr hd σSq τ₁ (optimalPower g hr hd η PA τ₀ τ₁ v₀) v₁ := by
  rcases hfeas with ⟨hec, -, -, hτ₁, hp, -, -⟩
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · simp
  · rw [sumThroughput_def, sumThroughput_def]
    have hpos₁ : 0 < 1 + (∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) / σSq := by
      have hsum : 0 ≤ ∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
      linarith [div_nonneg hsum hσ.le]
    have hle_arg :
        1 + (∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) / σSq ≤
          1 + (∑ k : Fin K,
            optimalPower g hr hd η PA τ₀ τ₁ v₀ k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) / σSq := by
      refine add_le_add_right (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) hσ.le) 1
      rw [optimalPower_apply_of_ne_zero g hr hd η PA τ₀ hτ₁_pos.ne' v₀ k]
      have hp_le : p k ≤ (η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) / τ₁ :=
        (le_div_iff₀ hτ₁_pos).2 (hec k)
      exact mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left
      ((Real.logb_le_logb one_lt_two hpos₁ (lt_of_lt_of_le hpos₁ hle_arg)).2 hle_arg) hτ₁_pos.le

/-- At any globally optimal solution of `(P1)` with positive uplink duration `0 < τ₁`, the energy
causality constraint `(4a)` holds with equality for every device `k` whose uplink effective
channel is nonzero. -/
theorem energyCausality_eq_of_isOptimalP1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hσ : 0 < σSq) (hτ₁ : 0 < τ₁)
    {p : Fin K → ℝ} {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hopt : IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p v₀ v₁)
    (k : Fin K) (heff : effectiveChannel g hr hd k v₁ ≠ 0) :
    p k * τ₁ = η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀ := by
  rcases hopt with ⟨⟨hec, hsumT, hτ₀, -, hp, hv₀, hv₁⟩, hmax⟩
  refine le_antisymm (hec k) (le_of_not_gt fun hlt ↦ ?_)
  let p' : Fin K → ℝ :=
    Function.update p k ((η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) / τ₁)
  have hp_lt : p k < p' k := by
    simp only [p', Function.update_self]
    exact (lt_div_iff₀ hτ₁).2 hlt
  have hp_le : ∀ j : Fin K, p j ≤ p' j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; exact hp_lt.le
    · simp only [p', Function.update_of_ne hjk, le_rfl]
  have hfeas' : IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p' v₀ v₁ := by
    refine ⟨fun j ↦ ?_, hsumT, hτ₀, hτ₁.le, fun j ↦ (hp j).trans (hp_le j), hv₀, hv₁⟩
    by_cases hjk : j = k
    · subst hjk
      simp only [p', Function.update_self, div_mul_cancel₀ _ hτ₁.ne', le_rfl]
    · simp only [p', Function.update_of_ne hjk]
      exact hec j
  have hnorm_pos : 0 < ‖effectiveChannel g hr hd k v₁‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr heff)
  have hsum_lt :
      ∑ j : Fin K, p j * ‖effectiveChannel g hr hd j v₁‖ ^ 2 <
        ∑ j : Fin K, p' j * ‖effectiveChannel g hr hd j v₁‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hp_le j) (sq_nonneg _)) ?_
    exact ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_right hp_lt hnorm_pos⟩
  have hpos₁ : 0 < 1 + (∑ j : Fin K, p j * ‖effectiveChannel g hr hd j v₁‖ ^ 2) / σSq := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin K, p j * ‖effectiveChannel g hr hd j v₁‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)
    linarith [div_nonneg hsum_nonneg hσ.le]
  have harg_lt :
      1 + (∑ j : Fin K, p j * ‖effectiveChannel g hr hd j v₁‖ ^ 2) / σSq <
        1 + (∑ j : Fin K, p' j * ‖effectiveChannel g hr hd j v₁‖ ^ 2) / σSq := by
    gcongr
  have hthr_lt : sumThroughput g hr hd σSq τ₁ p v₁ < sumThroughput g hr hd σSq τ₁ p' v₁ := by
    rw [sumThroughput_def, sumThroughput_def]
    exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two hpos₁ harg_lt) hτ₁
  exact not_lt_of_ge (hmax τ₀ τ₁ p' v₀ v₁ hfeas') hthr_lt

/-! ### Reduced Objective, Cauchy--Schwarz Bound, and Quartic Maximizer -/

/-- Weight coefficient $\alpha_k = \frac{\tau_0 P_{\mathrm{A}} \eta_k}{\tau_1 \sigma^2}$ in
problem `(5)`. -/
noncomputable def weightCoeff {K : ℕ} (η : Fin K → ℝ) (PA σSq τ₀ τ₁ : ℝ) (k : Fin K) : ℝ :=
  (τ₀ * PA * η k) / (τ₁ * σSq)

lemma weightCoeff_def {K : ℕ} (η : Fin K → ℝ) (PA σSq τ₀ τ₁ : ℝ) (k : Fin K) :
    weightCoeff η PA σSq τ₀ τ₁ k = (τ₀ * PA * η k) / (τ₁ * σSq) := rfl

lemma weightCoeff_nonneg {K : ℕ} {η : Fin K → ℝ} {PA σSq τ₀ τ₁ : ℝ}
    (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁)
    (k : Fin K) : 0 ≤ weightCoeff η PA σSq τ₀ τ₁ k := by
  rw [weightCoeff_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hτ₀ hPA) (hη k)) (mul_nonneg hτ₁ hσ.le)

/-- Reduced bilinear channel gain $\sum_{k=1}^K \alpha_k \lVert \mathrm{eff}_k(\bm{v}_0)
\rVert^2 \lVert \mathrm{eff}_k(\bm{v}_1) \rVert^2$ in `(5)`. -/
noncomputable def bilinearChannelGain {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (v₀ v₁ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * ‖effectiveChannel g hr hd k v₁‖ ^ 2

lemma bilinearChannelGain_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    bilinearChannelGain g hr hd α v₀ v₁ =
      ∑ k : Fin K,
        α k * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * ‖effectiveChannel g hr hd k v₁‖ ^ 2 := rfl

/-- Single-phase quartic channel gain $\sum_{k=1}^K \alpha_k \lVert \mathrm{eff}_k(\bm{v})
\rVert^4$. -/
noncomputable def quarticChannelGain {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (v : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k v‖ ^ 4

lemma quarticChannelGain_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (v : EuclideanSpace ℂ (Fin N)) :
    quarticChannelGain g hr hd α v =
      ∑ k : Fin K, α k * ‖effectiveChannel g hr hd k v‖ ^ 4 := rfl

lemma quarticChannelGain_nonneg {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (v : EuclideanSpace ℂ (Fin N)) :
    0 ≤ quarticChannelGain g hr hd α v :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (by positivity)

/-- Evaluating `bilinearChannelGain` on identical phase vectors `v` recovers
`quarticChannelGain`. -/
theorem quarticChannelGain_eq_bilinearChannelGain_diag {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ)
    (v : EuclideanSpace ℂ (Fin N)) :
    quarticChannelGain g hr hd α v = bilinearChannelGain g hr hd α v v := by
  rw [quarticChannelGain_def, bilinearChannelGain_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Evaluating `sumThroughput` at `optimalPower` expresses the signal-to-noise ratio in terms of
`bilinearChannelGain`. -/
theorem sumThroughput_optimalPower_eq {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq τ₀ τ₁ : ℝ} (hσ : 0 < σSq) (hτ₁ : τ₁ ≠ 0)
    (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    sumThroughput g hr hd σSq τ₁ (optimalPower g hr hd η PA τ₀ τ₁ v₀) v₁ =
      τ₁ * Real.logb 2
        (1 + bilinearChannelGain g hr hd (weightCoeff η PA σSq τ₀ τ₁) v₀ v₁) := by
  rw [sumThroughput_def, bilinearChannelGain_def]
  congr 3
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [optimalPower_apply_of_ne_zero g hr hd η PA τ₀ hτ₁ v₀ k, weightCoeff_def]
  field_simp [hσ.ne', hτ₁]

/-- Cauchy--Schwarz inequality `(7)`--`(8)` separating the downlink and uplink phase-shift
vectors in `bilinearChannelGain`. -/
theorem bilinearChannelGain_le_sqrt_mul_quarticChannelGain {K N : ℕ}
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    bilinearChannelGain g hr hd α v₀ v₁ ≤
      Real.sqrt
        (quarticChannelGain g hr hd α v₀ * quarticChannelGain g hr hd α v₁) := by
  let u₀ : EuclideanSpace ℝ (Fin K) :=
    WithLp.toLp 2 (fun k ↦ Real.sqrt (α k) * ‖effectiveChannel g hr hd k v₀‖ ^ 2)
  let u₁ : EuclideanSpace ℝ (Fin K) :=
    WithLp.toLp 2 (fun k ↦ Real.sqrt (α k) * ‖effectiveChannel g hr hd k v₁‖ ^ 2)
  have hinner : ⟪u₀, u₁⟫_ℝ = bilinearChannelGain g hr hd α v₀ v₁ := by
    rw [PiLp.inner_apply, bilinearChannelGain_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u₀, u₁, RCLike.inner_apply, conj_trivial]
    calc
      (Real.sqrt (α k) * ‖effectiveChannel g hr hd k v₁‖ ^ 2) *
          (Real.sqrt (α k) * ‖effectiveChannel g hr hd k v₀‖ ^ 2)
          = (Real.sqrt (α k) * Real.sqrt (α k)) *
              ‖effectiveChannel g hr hd k v₀‖ ^ 2 * ‖effectiveChannel g hr hd k v₁‖ ^ 2 := by
            ring
      _ = α k * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * ‖effectiveChannel g hr hd k v₁‖ ^ 2 := by
            rw [Real.mul_self_sqrt (hα k)]
  have hnorm₀ : ‖u₀‖ ^ 2 = quarticChannelGain g hr hd α v₀ := by
    rw [EuclideanSpace.norm_sq_eq, quarticChannelGain_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u₀, Real.norm_eq_abs, sq_abs]
    calc
      (Real.sqrt (α k) * ‖effectiveChannel g hr hd k v₀‖ ^ 2) ^ 2
          = (Real.sqrt (α k) * Real.sqrt (α k)) * ‖effectiveChannel g hr hd k v₀‖ ^ 4 := by ring
      _ = α k * ‖effectiveChannel g hr hd k v₀‖ ^ 4 := by rw [Real.mul_self_sqrt (hα k)]
  have hnorm₁ : ‖u₁‖ ^ 2 = quarticChannelGain g hr hd α v₁ := by
    rw [EuclideanSpace.norm_sq_eq, quarticChannelGain_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u₁, Real.norm_eq_abs, sq_abs]
    calc
      (Real.sqrt (α k) * ‖effectiveChannel g hr hd k v₁‖ ^ 2) ^ 2
          = (Real.sqrt (α k) * Real.sqrt (α k)) * ‖effectiveChannel g hr hd k v₁‖ ^ 4 := by ring
      _ = α k * ‖effectiveChannel g hr hd k v₁‖ ^ 4 := by rw [Real.mul_self_sqrt (hα k)]
  calc
    bilinearChannelGain g hr hd α v₀ v₁ = ⟪u₀, u₁⟫_ℝ := hinner.symm
    _ ≤ ‖u₀‖ * ‖u₁‖ := real_inner_le_norm u₀ u₁
    _ = Real.sqrt (‖u₀‖ ^ 2) * Real.sqrt (‖u₁‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (‖u₀‖ ^ 2 * ‖u₁‖ ^ 2) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (quarticChannelGain g hr hd α v₀ * quarticChannelGain g hr hd α v₁) := by
          rw [hnorm₀, hnorm₁]

/-- Upper bound `(9)` on `bilinearChannelGain` in terms of any unit-modulus maximizer `w` of
`quarticChannelGain`. -/
theorem bilinearChannelGain_le_quarticChannelGain_of_maximizer {K N : ℕ}
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) {w v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hv₀ : IsUnitPhase v₀) (hv₁ : IsUnitPhase v₁)
    (hw_max : ∀ v, IsUnitPhase v →
      quarticChannelGain g hr hd α v ≤ quarticChannelGain g hr hd α w) :
    bilinearChannelGain g hr hd α v₀ v₁ ≤ quarticChannelGain g hr hd α w := by
  refine (bilinearChannelGain_le_sqrt_mul_quarticChannelGain g hr hd hα v₀ v₁).trans ?_
  have h0 : quarticChannelGain g hr hd α v₀ ≤ quarticChannelGain g hr hd α w := hw_max v₀ hv₀
  have h1 : quarticChannelGain g hr hd α v₁ ≤ quarticChannelGain g hr hd α w := hw_max v₁ hv₁
  have hprod :
      quarticChannelGain g hr hd α v₀ * quarticChannelGain g hr hd α v₁ ≤
        quarticChannelGain g hr hd α w * quarticChannelGain g hr hd α w :=
    mul_le_mul h0 h1 (quarticChannelGain_nonneg g hr hd hα v₁)
      (quarticChannelGain_nonneg g hr hd hα w)
  calc
    Real.sqrt (quarticChannelGain g hr hd α v₀ * quarticChannelGain g hr hd α v₁)
        ≤ Real.sqrt (quarticChannelGain g hr hd α w * quarticChannelGain g hr hd α w) :=
          Real.sqrt_le_sqrt hprod
    _ = quarticChannelGain g hr hd α w :=
          Real.sqrt_mul_self (quarticChannelGain_nonneg g hr hd hα w)

/-- The set of unit-modulus IRS phase-shift vectors in `EuclideanSpace ℂ (Fin N)` is compact. -/
theorem isCompact_unitPhaseSet (N : ℕ) :
    IsCompact {v : EuclideanSpace ℂ (Fin N) | IsUnitPhase v} := by
  have heq :
      {v : EuclideanSpace ℂ (Fin N) | IsUnitPhase v} =
        ⋂ n : Fin N, {v : EuclideanSpace ℂ (Fin N) | ‖v n‖ = 1} := by
    ext v
    simp [isUnitPhase_iff]
  rw [heq]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_iInter fun n ↦ ?_
    exact isClosed_eq (continuous_norm.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) n))
      continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin N))]
    refine ⟨N, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hv' : ∀ n : Fin N, ‖v n‖ = 1 := by
      simpa using hv
    have hnsq : ‖v‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hv', one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      cases N with
      | zero => norm_num
      | succ n => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) N]

/-- `quarticChannelGain` is continuous in the IRS phase-shift vector `v`. -/
theorem continuous_quarticChannelGain {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ) :
    Continuous (quarticChannelGain g hr hd α) := by
  have heq : quarticChannelGain g hr hd α =
      fun v ↦ ∑ k : Fin K, α k * ‖star (hd k) + ⟪cascadeChannel g (hr k), v⟫_ℂ‖ ^ 4 := by
    ext v
    rw [quarticChannelGain_def]
    simp only [effectiveChannel_def]
  rw [heq]
  fun_prop

/-- Existence of a unit-modulus IRS phase-shift vector maximizing `quarticChannelGain`. -/
theorem exists_maximizer_quarticChannelGain {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (α : Fin K → ℝ) :
    ∃ w : EuclideanSpace ℂ (Fin N), IsUnitPhase w ∧
      ∀ v : EuclideanSpace ℂ (Fin N), IsUnitPhase v →
        quarticChannelGain g hr hd α v ≤ quarticChannelGain g hr hd α w := by
  have hne : ({v : EuclideanSpace ℂ (Fin N) | IsUnitPhase v}).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)), isUnitPhase_one⟩
  obtain ⟨w, hw, hwmax⟩ :=
    (isCompact_unitPhaseSet N).exists_isMaxOn hne
      (continuous_quarticChannelGain g hr hd α).continuousOn
  exact ⟨w, hw, fun v hv ↦ hwmax hv⟩

/-! ### Static-Phase Problem `(6)` and Proposition 1 -/

/-- Feasibility predicate for the static-phase problem `(6)` where identical IRS phase shifts
`v₀` are used in downlink WPT and uplink WIT. -/
def IsStaticP1Feasible {N : ℕ} (Tmax τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : Prop :=
  τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ IsUnitPhase v₀

lemma isStaticP1Feasible_def {N : ℕ} (Tmax τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsStaticP1Feasible Tmax τ₀ τ₁ v₀ =
      (τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ IsUnitPhase v₀) := rfl

@[simp, grind =]
lemma isStaticP1Feasible_iff {N : ℕ} (Tmax τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsStaticP1Feasible Tmax τ₀ τ₁ v₀ ↔
      τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ IsUnitPhase v₀ := Iff.rfl

/-- Objective function `(6a)` of the static-phase problem. -/
noncomputable def staticP1Objective {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  τ₁ * Real.logb 2
    (1 + (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (τ₁ * σSq))

lemma staticP1Objective_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ =
      τ₁ * Real.logb 2
        (1 + (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (τ₁ * σSq)) :=
  rfl

@[simp]
theorem staticP1Objective_zero_time {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq τ₀ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    staticP1Objective g hr hd η PA σSq τ₀ 0 v₀ = 0 := by
  simp [staticP1Objective_def]

/-- `staticP1Objective` matches `sumThroughput` evaluated at `optimalPower` with `v₁ = v₀`. -/
theorem staticP1Objective_eq_sumThroughput_optimalPower {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq τ₀ τ₁ : ℝ} (hσ : 0 < σSq) (v₀ : EuclideanSpace ℂ (Fin N)) :
    staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ =
      sumThroughput g hr hd σSq τ₁ (optimalPower g hr hd η PA τ₀ τ₁ v₀) v₀ := by
  by_cases hτ₁ : τ₁ = 0
  · subst hτ₁
    simp
  · rw [sumThroughput_optimalPower_eq g hr hd η hσ hτ₁ v₀ v₀,
      ← quarticChannelGain_eq_bilinearChannelGain_diag, staticP1Objective_def,
      quarticChannelGain_def]
    congr 3
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightCoeff_def]
    ring

/-- Set of achievable objective values of the static-phase problem `(6)`. -/
noncomputable def staticP1ValueSet {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
    IsStaticP1Feasible Tmax τ₀ τ₁ v₀ ∧ r = staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀}

lemma staticP1ValueSet_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) :
    staticP1ValueSet g hr hd η PA σSq Tmax =
      {r : ℝ | ∃ (τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
        IsStaticP1Feasible Tmax τ₀ τ₁ v₀ ∧ r = staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀} :=
  rfl

/-- Optimal value `sSup (staticP1ValueSet ...)` of the static-phase problem `(6)`. -/
noncomputable def staticP1OptimalVal {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) : ℝ :=
  sSup (staticP1ValueSet g hr hd η PA σSq Tmax)

lemma staticP1OptimalVal_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) :
    staticP1OptimalVal g hr hd η PA σSq Tmax = sSup (staticP1ValueSet g hr hd η PA σSq Tmax) := rfl

/-- Global optimality predicate for `(τ₀, τ₁, v₀)` in the static-phase problem `(6)`. -/
def IsOptimalStaticP1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : Prop :=
  IsStaticP1Feasible Tmax τ₀ τ₁ v₀ ∧
    ∀ τ₀' τ₁' v₀',
      IsStaticP1Feasible Tmax τ₀' τ₁' v₀' →
      staticP1Objective g hr hd η PA σSq τ₀' τ₁' v₀' ≤
        staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀

lemma isOptimalStaticP1_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsOptimalStaticP1 g hr hd η PA σSq Tmax τ₀ τ₁ v₀ =
      (IsStaticP1Feasible Tmax τ₀ τ₁ v₀ ∧
        ∀ τ₀' τ₁' v₀',
          IsStaticP1Feasible Tmax τ₀' τ₁' v₀' →
          staticP1Objective g hr hd η PA σSq τ₀' τ₁' v₀' ≤
            staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀) := rfl

/-- Proposition 1 (equal-phase sufficiency): for every feasible tuple `(τ₀, τ₁, p, v₀, v₁)` of
`(P1)`, there exist transmit powers `p'` and a common phase-shift vector `w` such that
`(τ₀, τ₁, p', w, w)` is feasible for `(P1)` and achieves at least as large sum throughput. -/
theorem exists_equalPhase_feasible_ge_of_isP1Feasible {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    {p : Fin K → ℝ} {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hfeas : IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁) :
    ∃ (p' : Fin K → ℝ) (w : EuclideanSpace ℂ (Fin N)),
      IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p' w w ∧
      sumThroughput g hr hd σSq τ₁ p v₁ ≤ sumThroughput g hr hd σSq τ₁ p' w := by
  have hfeas_copy := hfeas
  rcases hfeas with ⟨-, hsumT, hτ₀, hτ₁, -, hv₀, hv₁⟩
  let α : Fin K → ℝ := weightCoeff η PA σSq τ₀ τ₁
  have hα : ∀ k, 0 ≤ α k := weightCoeff_nonneg hη hPA hσ hτ₀ hτ₁
  obtain ⟨w, hw, hwmax⟩ := exists_maximizer_quarticChannelGain g hr hd α
  let p' : Fin K → ℝ := optimalPower g hr hd η PA τ₀ τ₁ w
  refine ⟨p', w, isP1Feasible_optimalPower g hr hd η hη hPA hsumT hτ₀ hτ₁ hw hw, ?_⟩
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · simp
  · refine (sumThroughput_le_optimalPower g hr hd η hσ hfeas_copy).trans ?_
    rw [sumThroughput_optimalPower_eq g hr hd η hσ hτ₁_pos.ne' v₀ v₁,
      sumThroughput_optimalPower_eq g hr hd η hσ hτ₁_pos.ne' w w,
      ← quarticChannelGain_eq_bilinearChannelGain_diag]
    have hpos₁ : 0 < 1 + bilinearChannelGain g hr hd α v₀ v₁ := by
      have hbi_nonneg : 0 ≤ bilinearChannelGain g hr hd α v₀ v₁ :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (hα k) (sq_nonneg _)) (sq_nonneg _)
      linarith
    have hle_arg :
        1 + bilinearChannelGain g hr hd α v₀ v₁ ≤ 1 + quarticChannelGain g hr hd α w := by
      linarith [bilinearChannelGain_le_quarticChannelGain_of_maximizer g hr hd hα hv₀ hv₁ hwmax]
    exact mul_le_mul_of_nonneg_left
      ((Real.logb_le_logb one_lt_two hpos₁ (lt_of_lt_of_le hpos₁ hle_arg)).2 hle_arg) hτ₁_pos.le

/-- Proposition 1 (value equivalence): the optimal sum throughput of the static-phase problem
`(6)` equals the optimal sum throughput of dynamic-phase `(P1)`. -/
theorem staticP1OptimalVal_eq_p1OptimalVal {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) :
    staticP1OptimalVal g hr hd η PA σSq Tmax = p1OptimalVal g hr hd η PA σSq Tmax := by
  have hsub : staticP1ValueSet g hr hd η PA σSq Tmax ⊆ p1ValueSet g hr hd η PA σSq Tmax := by
    rintro r ⟨τ₀, τ₁, v₀, ⟨hsumT, hτ₀, hτ₁, hv₀⟩, rfl⟩
    refine ⟨τ₀, τ₁, optimalPower g hr hd η PA τ₀ τ₁ v₀, v₀, v₀,
      isP1Feasible_optimalPower g hr hd η hη hPA hsumT hτ₀ hτ₁ hv₀ hv₀,
      staticP1Objective_eq_sumThroughput_optimalPower g hr hd η hσ v₀⟩
  by_cases hT : Tmax < 0
  · have hemp1 : p1ValueSet g hr hd η PA σSq Tmax = ∅ := by
      ext r
      simp only [mem_p1ValueSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro τ₀ τ₁ p v₀ v₁ ⟨-, hsumT, hτ₀, hτ₁, -⟩ -
      linarith
    have hemp2 : staticP1ValueSet g hr hd η PA σSq Tmax = ∅ :=
      Set.eq_empty_of_subset hsub hemp1
    rw [staticP1OptimalVal_def, p1OptimalVal_def, hemp1, hemp2]
  · push Not at hT
    have hne : (staticP1ValueSet g hr hd η PA σSq Tmax).Nonempty :=
      ⟨0, 0, 0, WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)),
        ⟨by simpa using hT, le_rfl, le_rfl, isUnitPhase_one⟩,
        (staticP1Objective_zero_time g hr hd η PA σSq 0 _).symm⟩
    have hbdd : BddAbove (p1ValueSet g hr hd η PA σSq Tmax) :=
      bddAbove_p1ValueSet g hr hd η hη hPA hσ hT
    rw [staticP1OptimalVal_def, p1OptimalVal_def]
    refine (csSup_le_csSup hbdd hne hsub).antisymm (csSup_le (hne.mono hsub) ?_)
    rintro r ⟨τ₀, τ₁, p, v₀, v₁, hfeas, rfl⟩
    obtain ⟨p', w, hfeas', hle⟩ :=
      exists_equalPhase_feasible_ge_of_isP1Feasible g hr hd η hη hPA hσ hfeas
    have hfeas'_copy := hfeas'
    rcases hfeas' with ⟨-, hsumT, hτ₀, hτ₁, -, hw, -⟩
    refine hle.trans ?_
    have hle_opt : sumThroughput g hr hd σSq τ₁ p' w ≤
        staticP1Objective g hr hd η PA σSq τ₀ τ₁ w := by
      rw [staticP1Objective_eq_sumThroughput_optimalPower g hr hd η hσ w]
      exact sumThroughput_le_optimalPower g hr hd η hσ hfeas'_copy
    exact hle_opt.trans (le_csSup (hbdd.mono hsub)
      ⟨τ₀, τ₁, w, ⟨hsumT, hτ₀, hτ₁, hw⟩, rfl⟩)

/-- Any globally optimal solution `(τ₀⋆, τ₁⋆, w⋆)` of the static-phase problem `(6)` lifts to a
globally optimal solution `(τ₀⋆, τ₁⋆, optimalPower ..., w⋆, w⋆)` of `(P1)` with identical
downlink and uplink phase shifts. -/
theorem isOptimalP1_of_isOptimalStaticP1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    {w : EuclideanSpace ℂ (Fin N)}
    (hopt : IsOptimalStaticP1 g hr hd η PA σSq Tmax τ₀ τ₁ w) :
    IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ (optimalPower g hr hd η PA τ₀ τ₁ w) w w := by
  rcases hopt with ⟨⟨hsumT, hτ₀, hτ₁, hw⟩, hmax⟩
  refine ⟨isP1Feasible_optimalPower g hr hd η hη hPA hsumT hτ₀ hτ₁ hw hw, ?_⟩
  intro τ₀' τ₁' p' v₀' v₁' hfeas'
  obtain ⟨p'', w', hfeas'', hle⟩ :=
    exists_equalPhase_feasible_ge_of_isP1Feasible g hr hd η hη hPA hσ hfeas'
  have hfeas''_copy := hfeas''
  rcases hfeas'' with ⟨-, hsumT', hτ₀', hτ₁', -, hw', -⟩
  rw [← staticP1Objective_eq_sumThroughput_optimalPower g hr hd η hσ w]
  refine hle.trans ?_
  have hle_stat : sumThroughput g hr hd σSq τ₁' p'' w' ≤
      staticP1Objective g hr hd η PA σSq τ₀' τ₁' w' := by
    rw [staticP1Objective_eq_sumThroughput_optimalPower g hr hd η hσ w']
    exact sumThroughput_le_optimalPower g hr hd η hσ hfeas''_copy
  exact hle_stat.trans (hmax τ₀' τ₁' w' ⟨hsumT', hτ₀', hτ₁', hw'⟩)

/-- Clarification of Proposition 1: when direct channels vanish (`hd = 0`) and `1 ≤ N`, any
globally optimal tuple `(τ₀, τ₁, p, v₀, v₁)` of `(P1)` remains globally optimal when `v₁` is
negated to `-v₁`, so there always exists a globally optimal tuple with distinct downlink and
uplink IRS phase-shift vectors. -/
theorem exists_distinct_optimal_phases_of_zero_direct {K N : ℕ} (hN : 1 ≤ N)
    (g : EuclideanSpace ℂ (Fin N)) (hr : Fin K → EuclideanSpace ℂ (Fin N))
    (η : Fin K → ℝ) {PA σSq Tmax τ₀ τ₁ : ℝ} {p : Fin K → ℝ}
    {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hopt : IsOptimalP1 g hr 0 η PA σSq Tmax τ₀ τ₁ p v₀ v₁) :
    ∃ v₁' : EuclideanSpace ℂ (Fin N),
      IsOptimalP1 g hr 0 η PA σSq Tmax τ₀ τ₁ p v₀ v₁' ∧ v₀ ≠ v₁' := by
  have hneg_opt : IsOptimalP1 g hr 0 η PA σSq Tmax τ₀ τ₁ p v₀ (-v₁) := by
    rcases hopt with ⟨⟨hec, hsumT, hτ₀, hτ₁, hp, hv₀, hv₁⟩, hmax⟩
    have hthr : sumThroughput g hr (0 : Fin K → ℂ) σSq τ₁ p (-v₁) =
        sumThroughput g hr (0 : Fin K → ℂ) σSq τ₁ p v₁ := by
      rw [sumThroughput_def, sumThroughput_def]
      have hsum_eq :
          (∑ k : Fin K, p k * ‖effectiveChannel g hr (0 : Fin K → ℂ) k (-v₁)‖ ^ 2) =
            ∑ k : Fin K, p k * ‖effectiveChannel g hr (0 : Fin K → ℂ) k v₁‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heff : ‖effectiveChannel g hr (0 : Fin K → ℂ) k (-v₁)‖ =
            ‖effectiveChannel g hr (0 : Fin K → ℂ) k v₁‖ := by
          simpa [neg_one_smul] using
            effectiveChannel_smul_unit (K := K) g hr k v₁ (c := (-1 : ℂ)) (by norm_num)
        rw [heff]
      rw [hsum_eq]
    refine ⟨⟨hec, hsumT, hτ₀, hτ₁, hp, hv₀, hv₁.neg⟩, fun τ₀' τ₁' p' v₀' v₁' hfeas' ↦ ?_⟩
    rw [hthr]
    exact hmax τ₀' τ₁' p' v₀' v₁' hfeas'
  by_cases h : v₀ = v₁
  · refine ⟨-v₁, hneg_opt, ?_⟩
    intro heq
    have h1 : v₁ = -v₁ := h.symm.trans heq
    have idx : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
    have hcoord : v₁ idx = -v₁ idx := congrArg (fun x ↦ x idx) h1
    have hv1_ne : v₁ idx ≠ 0 := by
      intro hz
      have hnorm := hopt.1.2.2.2.2.2.2 idx
      simp [hz] at hnorm
    have h2 : (2 : ℂ) * v₁ idx = 0 := by
      calc
        (2 : ℂ) * v₁ idx = v₁ idx + v₁ idx := two_mul _
        _ = v₁ idx + (-v₁ idx) := congrArg (v₁ idx + ·) hcoord
        _ = 0 := add_neg_cancel _
    rcases mul_eq_zero.mp h2 with htwo | hzero
    · norm_num at htwo
    · exact hv1_ne hzero
  · exact ⟨v₁, hopt, h⟩

private lemma continuousOn_staticTimeObjective {γ Tmax : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ Tmax) :
    ContinuousOn (fun x : ℝ ↦ x * Real.logb 2 (1 + γ * (Tmax - x) / x)) (Set.Icc 0 Tmax) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp
  · rcases hT.eq_or_lt with rfl | hT_pos
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
        have hx0 : x = 0 := le_antisymm hx.2 hx.1
        subst hx0
        simp
    · let L : ℝ → ℝ := fun x ↦ x + γ * (Tmax - x)
      have hL_pos : ∀ x ∈ Set.Icc 0 Tmax, 0 < L x := fun x hx ↦ by
        rcases hx.1.eq_or_lt with rfl | hx_pos
        · dsimp [L]; linarith [mul_pos hγ_pos hT_pos]
        · have : 0 ≤ γ * (Tmax - x) := mul_nonneg hγ_pos.le (sub_nonneg.mpr hx.2)
          dsimp [L]; linarith
      have heq : Set.EqOn (fun x : ℝ ↦ x * Real.logb 2 (1 + γ * (Tmax - x) / x))
          (fun x ↦ (x * Real.log (L x) - x * Real.log x) / Real.log 2) (Set.Icc 0 Tmax) := by
        intro x hx
        rcases hx.1.eq_or_lt with rfl | hx_pos
        · simp
        · dsimp only
          rw [Real.logb]
          have h1 : 1 + γ * (Tmax - x) / x = L x / x := by
            dsimp [L]; field_simp [hx_pos.ne']
          rw [h1, Real.log_div (hL_pos x hx).ne' hx_pos.ne']
          ring
      have hcontL : ContinuousOn (fun x ↦ x * Real.log (L x)) (Set.Icc 0 Tmax) :=
        continuousOn_id.mul
          (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ (hL_pos x hx).ne')
      exact ((hcontL.sub Real.continuous_mul_log.continuousOn).div_const (Real.log 2)).congr heq

/-- Existence of a global maximizer `(τ₀, τ₁, v₀)` for the static-phase problem `(6)` whenever
system parameters are nonnegative and `0 < σSq`. -/
theorem exists_isOptimalStaticP1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax) :
    ∃ (τ₀ τ₁ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
      IsOptimalStaticP1 g hr hd η PA σSq Tmax τ₀ τ₁ v₀ := by
  let α : Fin K → ℝ := fun k ↦ (PA * η k) / σSq
  have hα : ∀ k, 0 ≤ α k := fun k ↦ div_nonneg (mul_nonneg hPA (hη k)) hσ.le
  obtain ⟨w, hw, hwmax⟩ := exists_maximizer_quarticChannelGain g hr hd α
  let γ : ℝ := quarticChannelGain g hr hd α w
  have hγ : 0 ≤ γ := quarticChannelGain_nonneg g hr hd hα w
  let f : ℝ → ℝ := fun τ₁ ↦ τ₁ * Real.logb 2 (1 + γ * (Tmax - τ₁) / τ₁)
  obtain ⟨τ₁, hτ₁_mem, hτ₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
      (continuousOn_staticTimeObjective hγ hT)
  have hobj_eq : ∀ τ₀' τ₁' v₀',
      staticP1Objective g hr hd η PA σSq τ₀' τ₁' v₀' =
        τ₁' * Real.logb 2 (1 + quarticChannelGain g hr hd α v₀' * τ₀' / τ₁') := by
    intro τ₀' τ₁' v₀'
    by_cases h0 : τ₁' = 0
    · subst h0; simp
    · rw [staticP1Objective_def, quarticChannelGain_def]
      congr 3
      rw [Finset.sum_mul, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [α]
      field_simp [hσ.ne', h0]
  refine ⟨Tmax - τ₁, τ₁, w, ⟨by linarith, sub_nonneg.mpr hτ₁_mem.2, hτ₁_mem.1, hw⟩, ?_⟩
  rintro τ₀' τ₁' v₀' ⟨hsum', hτ₀', hτ₁', hv₀'⟩
  have hτ₁'_mem : τ₁' ∈ Set.Icc 0 Tmax := ⟨hτ₁', by linarith⟩
  have hle_f : staticP1Objective g hr hd η PA σSq τ₀' τ₁' v₀' ≤ f τ₁' := by
    rcases hτ₁'.eq_or_lt with rfl | hτ₁'_pos
    · simp [f]
    · rw [hobj_eq]
      dsimp only [f]
      have hgain_le : quarticChannelGain g hr hd α v₀' ≤ γ := hwmax v₀' hv₀'
      have hgain_nonneg : 0 ≤ quarticChannelGain g hr hd α v₀' :=
        quarticChannelGain_nonneg g hr hd hα v₀'
      have hτ₀'_le : τ₀' ≤ Tmax - τ₁' := by linarith
      have hprod_le : quarticChannelGain g hr hd α v₀' * τ₀' ≤ γ * (Tmax - τ₁') :=
        mul_le_mul hgain_le hτ₀'_le hτ₀' hγ
      have hpos₁ : 0 < 1 + quarticChannelGain g hr hd α v₀' * τ₀' / τ₁' := by positivity
      have harg_le :
          1 + quarticChannelGain g hr hd α v₀' * τ₀' / τ₁' ≤ 1 + γ * (Tmax - τ₁') / τ₁' := by
        gcongr
      exact mul_le_mul_of_nonneg_left
        ((Real.logb_le_logb one_lt_two hpos₁ (lt_of_lt_of_le hpos₁ harg_le)).2 harg_le) hτ₁'_pos.le
  refine hle_f.trans ((hτ₁_max hτ₁'_mem).trans ?_)
  rw [hobj_eq (Tmax - τ₁) τ₁ w]

/-- Existence of a globally optimal solution of `(P1)` with identical downlink and uplink IRS
phase-shift vectors (`v₀ = v₁`) whenever system parameters are nonnegative and `0 < σSq`. -/
theorem exists_isOptimalP1_equalPhase {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax) :
    ∃ (τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℂ (Fin N)),
      IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p w w := by
  obtain ⟨τ₀, τ₁, w, hopt⟩ := exists_isOptimalStaticP1 g hr hd η hη hPA hσ hT
  exact ⟨τ₀, τ₁, optimalPower g hr hd η PA τ₀ τ₁ w, w,
    isOptimalP1_of_isOptimalStaticP1 g hr hd η hη hPA hσ hopt⟩

/-- Unconditional non-degenerate witness for `IsOptimalP1` with strictly positive parameters and
strictly positive optimal sum throughput whose downlink and uplink optimal phase-shift vectors are
distinct (`v₀ ≠ v₁`), refuting literal uniqueness in Proposition 1. -/
theorem exists_distinct_optimal_phases_P1_witness :
    ∃ (g : EuclideanSpace ℂ (Fin 1)) (hr : Fin 1 → EuclideanSpace ℂ (Fin 1))
      (hd : Fin 1 → ℂ) (η : Fin 1 → ℝ) (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin 1 → ℝ)
      (v₀ v₁ : EuclideanSpace ℂ (Fin 1)),
      0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
      IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p v₀ v₁ ∧
      v₀ ≠ v₁ ∧ 0 < sumThroughput g hr hd σSq τ₁ p v₁ := by
  let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  obtain ⟨τ₀, τ₁, p, w, hopt⟩ :=
    exists_isOptimalP1_equalPhase u (fun _ : Fin 1 ↦ u) (0 : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (1 : ℝ))
      (PA := 1) (σSq := 1) (Tmax := 2) (fun _ ↦ zero_le_one) zero_le_one one_pos (by norm_num)
  obtain ⟨v₁', hopt', hne⟩ :=
    exists_distinct_optimal_phases_of_zero_direct (K := 1) (N := 1) le_rfl u (fun _ ↦ u)
      (fun _ ↦ 1) hopt
  refine ⟨u, fun _ ↦ u, 0, fun _ ↦ 1, 1, 1, 2, τ₀, τ₁, p, w, v₁',
    one_pos, one_pos, two_pos, fun _ ↦ ⟨one_pos, le_rfl⟩, hopt', hne, ?_⟩
  have heff : effectiveChannel u (fun _ : Fin 1 ↦ u) 0 (0 : Fin 1) u = 1 := by
    simp [effectiveChannel_def, PiLp.inner_apply, u]
  have hfeas_ref :
      IsP1Feasible u (fun _ : Fin 1 ↦ u) 0 (fun _ ↦ 1) 1 2 1 1 (fun _ ↦ 1) u u := by
    refine ⟨fun k ↦ ?_, by norm_num, zero_le_one, zero_le_one, fun _ ↦ zero_le_one,
      isUnitPhase_one, isUnitPhase_one⟩
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp [heff]
  have hval_ref : sumThroughput u (fun _ : Fin 1 ↦ u) 0 1 1 (fun _ ↦ 1) u = 1 := by
    rw [sumThroughput_def, Fin.sum_univ_one]
    simp only [heff, norm_one, one_pow, mul_one, div_one, one_mul]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
  calc
    (0 : ℝ) < 1 := one_pos
    _ = sumThroughput u (fun _ ↦ u) 0 1 1 (fun _ ↦ 1) u := hval_ref.symm
    _ ≤ sumThroughput u (fun _ ↦ u) 0 1 τ₁ p v₁' := hopt'.2 1 1 (fun _ ↦ 1) u u hfeas_ref

/-- Unconditional non-degenerate witness for `IsOptimalStaticP1` and `IsOptimalP1` with nonzero
direct channels (`hd ≠ 0`), strictly positive parameters, and strictly positive optimal objective
for `K = 2, N = 2`. -/
theorem exists_isOptimalStaticP1_and_isOptimalP1_nontrivial_witness :
    ∃ (g : EuclideanSpace ℂ (Fin 2)) (hr : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hd : Fin 2 → ℂ)
      (η : Fin 2 → ℝ) (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin 2 → ℝ)
      (w : EuclideanSpace ℂ (Fin 2)),
      hd ≠ 0 ∧ 0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
        IsOptimalStaticP1 g hr hd η PA σSq Tmax τ₀ τ₁ w ∧
        IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p w w ∧
        0 < staticP1Objective g hr hd η PA σSq τ₀ τ₁ w ∧
        0 < sumThroughput g hr hd σSq τ₁ p w := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hr : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u
  let hd : Fin 2 → ℂ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun _ ↦ 1
  have hhd : hd ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  obtain ⟨τ₀, τ₁, w, hopt⟩ :=
    exists_isOptimalStaticP1 u hr hd η (PA := 1) (σSq := 1) (Tmax := 2)
      (fun _ ↦ zero_le_one) zero_le_one one_pos (by norm_num)
  let p : Fin 2 → ℝ := optimalPower u hr hd η 1 τ₀ τ₁ w
  have hoptP1 : IsOptimalP1 u hr hd η 1 1 2 τ₀ τ₁ p w w :=
    isOptimalP1_of_isOptimalStaticP1 u hr hd η (fun _ ↦ zero_le_one) zero_le_one one_pos hopt
  have heff : ∀ k : Fin 2, effectiveChannel u hr hd k u = 3 := by
    intro k
    rw [effectiveChannel_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [cascadeChannel_apply, RCLike.inner_apply, starRingEnd_apply, u, hr, hd]
    norm_num
  have hfeas_ref : IsStaticP1Feasible 2 1 1 u :=
    ⟨by norm_num, zero_le_one, zero_le_one, isUnitPhase_one⟩
  have hval_ref : staticP1Objective u hr hd η 1 1 1 1 u = Real.logb 2 163 := by
    rw [staticP1Objective_def, Fin.sum_univ_two, heff 0, heff 1]
    simp only [η]
    norm_num
  have hobj_pos : 0 < staticP1Objective u hr hd η 1 1 τ₀ τ₁ w := by
    calc
      (0 : ℝ) < Real.logb 2 163 := Real.logb_pos one_lt_two (by norm_num)
      _ = staticP1Objective u hr hd η 1 1 1 1 u := hval_ref.symm
      _ ≤ staticP1Objective u hr hd η 1 1 τ₀ τ₁ w := hopt.2 1 1 u hfeas_ref
  have hthr_pos : 0 < sumThroughput u hr hd 1 τ₁ p w := by
    rw [← staticP1Objective_eq_sumThroughput_optimalPower u hr hd η one_pos w]
    exact hobj_pos
  exact ⟨u, hr, hd, η, 1, 1, 2, τ₀, τ₁, p, w, hhd, one_pos, one_pos, two_pos,
    fun _ ↦ ⟨one_pos, le_rfl⟩, hopt, hoptP1, hobj_pos, hthr_pos⟩

/-- Unconditional non-degenerate witness for `IsOptimalP1` with strictly positive parameters and
strictly positive optimal sum throughput whose downlink and uplink optimal phase-shift vectors are
distinct (`v₀ ≠ v₁`) for `K = 2, N = 2`. -/
theorem exists_distinct_optimal_phases_P1_nontrivial_witness :
    ∃ (g : EuclideanSpace ℂ (Fin 2)) (hr : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hd : Fin 2 → ℂ)
      (η : Fin 2 → ℝ) (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin 2 → ℝ)
      (v₀ v₁ : EuclideanSpace ℂ (Fin 2)),
      0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
        IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p v₀ v₁ ∧
        v₀ ≠ v₁ ∧ 0 < sumThroughput g hr hd σSq τ₁ p v₁ := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hr : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u
  obtain ⟨τ₀, τ₁, p, w, hopt⟩ :=
    exists_isOptimalP1_equalPhase u hr (0 : Fin 2 → ℂ) (fun _ : Fin 2 ↦ (1 : ℝ))
      (PA := 1) (σSq := 1) (Tmax := 2) (fun _ ↦ zero_le_one) zero_le_one one_pos (by norm_num)
  obtain ⟨v₁', hopt', hne⟩ :=
    exists_distinct_optimal_phases_of_zero_direct (K := 2) (N := 2) (by decide : 1 ≤ 2) u hr
      (fun _ ↦ 1) hopt
  refine ⟨u, hr, 0, fun _ ↦ 1, 1, 1, 2, τ₀, τ₁, p, w, v₁',
    one_pos, one_pos, two_pos, fun _ ↦ ⟨one_pos, le_rfl⟩, hopt', hne, ?_⟩
  have heff : ∀ k : Fin 2, effectiveChannel u hr (0 : Fin 2 → ℂ) k u = 2 := by
    intro k
    rw [effectiveChannel_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Pi.zero_apply, star_zero, zero_add, cascadeChannel_apply, RCLike.inner_apply,
      starRingEnd_apply, u, hr]
    norm_num
  have hfeas_ref :
      IsP1Feasible u hr (0 : Fin 2 → ℂ) (fun _ ↦ 1) 1 2 1 1 (fun _ ↦ 4) u u := by
    refine ⟨fun k ↦ ?_, by norm_num, zero_le_one, zero_le_one, fun _ ↦ by norm_num,
      isUnitPhase_one, isUnitPhase_one⟩
    rw [heff k]
    norm_num
  have hval_ref :
      sumThroughput u hr (0 : Fin 2 → ℂ) 1 1 (fun _ ↦ 4) u = Real.logb 2 33 := by
    rw [sumThroughput_def, Fin.sum_univ_two, heff 0, heff 1]
    norm_num
  calc
    (0 : ℝ) < Real.logb 2 33 := Real.logb_pos one_lt_two (by norm_num)
    _ = sumThroughput u hr (0 : Fin 2 → ℂ) 1 1 (fun _ ↦ 4) u := hval_ref.symm
    _ ≤ sumThroughput u hr (0 : Fin 2 → ℂ) 1 τ₁ p v₁' :=
      hopt'.2 1 1 (fun _ ↦ 4) u u hfeas_ref

end Papers.arxiv_2102_08739
