module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Decay Rate and Exponent Optimization for Degenerate Kelvin-Voigt Beams

This module formalizes the piecewise polynomial stability decay-rate function $\tau(\alpha)$ and
the parameter optimization analysis from Section 5 of Fathi Hassine, *Stabilization for
Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping* (`arXiv:2111.06431v1`,
`Beam_KV.tex`, Figure `DecayRateBeam.pdf`).

## Main declarations

- `decayRate`: the piecewise decay rate $\tau(\alpha)$ on $(0, 5)$ (`Theorem 2.1`,
  Figure `DecayRateBeam.pdf`).
- `one_lt_decayRate`, `decayRate_five_thirds`, `decayRate_one`, `decayRate_three`,
  `decayRate_le_five_halves`, `decayRate_lt_five_halves`, `isMaxOn_decayRate_five_thirds`,
  `strictMonoOn_decayRate_Ioc`, `strictAntiOn_decayRate_Ico`, `continuousAt_decayRate`,
  `continuousOn_decayRate`, `tendsto_decayRate_zero`, `tendsto_decayRate_five`: analytical
  properties, global maximum, continuity, and boundary limits of $\tau(\alpha)$.
- `IsFirstDerivHardyExponent`, `IsHardyExponentPair`, `IsValidDelta`, `pZero`, `pMain`,
  `IsAdmissibleParams`: Hardy-weight exponent admissibility predicates and resolvent-estimate
  exponents (`(4.28)`, `(4.30)`, `(4.31)`, `(4.54)`, `(4.55)`, `(4.63)`, `(4.38)`, `(4.76)`,
  `(5.1)`).
- `exists_isAdmissibleParams_of_gt` and `two_div_decayRate_le_of_isAdmissibleParams`: admissibility
  of $\gamma = 2 / \tau(\alpha) + \varepsilon$ for every $\varepsilon > 0$ across all four regimes
  of $\alpha \in (0, 5)$ and optimality of the infimum $2 / \tau(\alpha)$ (`(5.1)`–`(5.21)`).

## Source correspondence

- `Beam_KV.tex`, Section 2 (`Theorem 2.1`) and Figure 1 (`DecayRateBeam.pdf`).
- `Beam_KV.tex`, Section 4 (`(4.28)`, `(4.30)`, `(4.31)`, `(4.38)`, `(4.54)`, `(4.55)`,
  `(4.63)`, `(4.76)`, `(4.85)`).
- `Beam_KV.tex`, Section 5 (`(5.1)`–`(5.21)`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2111_06431

public section

open Filter Set
open scoped Topology

/-! ### Decay rate function $\tau(\alpha)$ -/

/-- The polynomial stability decay-rate exponent $\tau(\alpha)$ as a function of the damping
degeneracy order $\alpha \in (0, 5)$:
- $(5 - \alpha) / (3 - \alpha)$ for $\alpha \le 5 / 3$,
- $(5 + \alpha) / (1 + \alpha)$ for $5 / 3 < \alpha \le 3$,
- $4 / (\alpha - 1)$ for $3 < \alpha$. -/
@[expose]
noncomputable def decayRate (α : ℝ) : ℝ :=
  if α ≤ 5 / 3 then (5 - α) / (3 - α)
  else if α ≤ 3 then (5 + α) / (1 + α)
  else 4 / (α - 1)

theorem decayRate_def (α : ℝ) :
    decayRate α =
      if α ≤ 5 / 3 then (5 - α) / (3 - α)
      else if α ≤ 3 then (5 + α) / (1 + α)
      else 4 / (α - 1) :=
  rfl

@[simp]
theorem decayRate_of_le_five_thirds {α : ℝ} (h : α ≤ 5 / 3) :
    decayRate α = (5 - α) / (3 - α) := by
  simp only [decayRate_def, h, ↓reduceIte]

@[simp]
theorem decayRate_of_five_thirds_lt_of_le_three {α : ℝ} (h₁ : 5 / 3 < α) (h₂ : α ≤ 3) :
    decayRate α = (5 + α) / (1 + α) := by
  have h₁' : ¬ α ≤ 5 / 3 := not_le.mpr h₁
  simp only [decayRate_def, h₁', h₂, ↓reduceIte]

@[simp]
theorem decayRate_of_three_lt {α : ℝ} (h : 3 < α) :
    decayRate α = 4 / (α - 1) := by
  have h₁ : ¬ α ≤ 5 / 3 := by linarith
  have h₂ : ¬ α ≤ 3 := not_le.mpr h
  simp only [decayRate_def, h₁, h₂, ↓reduceIte]

/-- At the peak $\alpha = 5 / 3$, the decay rate attains $\tau(5 / 3) = 5 / 2$. -/
theorem decayRate_five_thirds : decayRate (5 / 3) = 5 / 2 := by
  rw [decayRate_of_le_five_thirds le_rfl]
  norm_num

/-- At $\alpha = 1$, the decay rate is $\tau(1) = 2$. -/
theorem decayRate_one : decayRate 1 = 2 := by
  rw [decayRate_of_le_five_thirds (by norm_num)]
  norm_num

/-- At the regime transition $\alpha = 3$, the decay rate is $\tau(3) = 2$. -/
theorem decayRate_three : decayRate 3 = 2 := by
  rw [decayRate_of_five_thirds_lt_of_le_three (by norm_num) le_rfl]
  norm_num

/-- Strictly between $0$ and $5$, the decay rate satisfies $\tau(\alpha) > 1$. -/
theorem one_lt_decayRate {α : ℝ} (hα : α ∈ Ioo 0 5) : 1 < decayRate α := by
  rcases hα with ⟨hα₀, hα₅⟩
  by_cases h₁ : α ≤ 5 / 3
  · rw [decayRate_of_le_five_thirds h₁, one_lt_div (by linarith)]
    linarith
  · push Not at h₁
    by_cases h₂ : α ≤ 3
    · rw [decayRate_of_five_thirds_lt_of_le_three h₁ h₂, one_lt_div (by linarith)]
      linarith
    · push Not at h₂
      rw [decayRate_of_three_lt h₂, one_lt_div (by linarith)]
      linarith

/-- On $(0, 5)$, the decay rate is bounded above by its maximum $\tau(5 / 3) = 5 / 2$. -/
theorem decayRate_le_five_halves {α : ℝ} (hα : α ∈ Ioo 0 5) : decayRate α ≤ 5 / 2 := by
  rcases hα with ⟨hα₀, hα₅⟩
  by_cases h₁ : α ≤ 5 / 3
  · rw [decayRate_of_le_five_thirds h₁, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · push Not at h₁
    by_cases h₂ : α ≤ 3
    · rw [decayRate_of_five_thirds_lt_of_le_three h₁ h₂,
        div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · push Not at h₂
      rw [decayRate_of_three_lt h₂, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith

/-- The decay rate $\tau(\alpha)$ is strictly increasing on $(0, 5 / 3]$. -/
theorem strictMonoOn_decayRate_Ioc : StrictMonoOn decayRate (Ioc 0 (5 / 3)) := by
  intro x hx y hy hxy
  rw [decayRate_of_le_five_thirds hx.2, decayRate_of_le_five_thirds hy.2,
    div_lt_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
  nlinarith

/-- The decay rate $\tau(\alpha)$ is strictly decreasing on $[5 / 3, 5)$. -/
theorem strictAntiOn_decayRate_Ico : StrictAntiOn decayRate (Ico (5 / 3) 5) := by
  intro x hx y hy hxy
  have hx_mid : ∀ {z : ℝ}, z ∈ Ico (5 / 3) 5 → z ≤ 3 → decayRate z = (5 + z) / (1 + z) := by
    intro z hz hz3
    rcases eq_or_lt_of_le hz.1 with rfl | hz'
    · rw [decayRate_five_thirds]
      norm_num
    · exact decayRate_of_five_thirds_lt_of_le_three hz' hz3
  by_cases hy3 : y ≤ 3
  · rw [hx_mid hx (by linarith), hx_mid hy hy3,
      div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
    nlinarith
  · push Not at hy3
    rw [decayRate_of_three_lt hy3]
    by_cases hx3 : x ≤ 3
    · rw [hx_mid hx hx3, div_lt_div_iff₀ (by linarith) (by linarith [hx.1])]
      nlinarith [hx.1]
    · push Not at hx3
      rw [decayRate_of_three_lt hx3, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith

/-- The decay rate $\tau(\alpha)$ attains its global maximum on $(0, 5)$ at $\alpha = 5 / 3$. -/
theorem isMaxOn_decayRate_five_thirds : IsMaxOn decayRate (Ioo 0 5) (5 / 3) :=
  isMaxOn_Ioo_of_mono_anti strictMonoOn_decayRate_Ioc.monotoneOn
    strictAntiOn_decayRate_Ico.antitoneOn

/-- For every $\alpha \in (0, 5)$ with $\alpha \neq 5 / 3$, we have $\tau(\alpha) < 5 / 2$. -/
theorem decayRate_lt_five_halves {α : ℝ} (hα : α ∈ Ioo 0 5) (hne : α ≠ 5 / 3) :
    decayRate α < 5 / 2 := by
  rw [← decayRate_five_thirds]
  rcases lt_trichotomy α (5 / 3) with hlt | rfl | hgt
  · exact strictMonoOn_decayRate_Ioc ⟨hα.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact strictAntiOn_decayRate_Ico ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hα.2⟩ hgt

/-- The decay rate $\tau(\alpha)$ is continuous at every $\alpha \in (0, 5)$. -/
theorem continuousAt_decayRate {α : ℝ} (hα : α ∈ Ioo 0 5) : ContinuousAt decayRate α := by
  rcases lt_trichotomy α (5 / 3) with hlt₁ | rfl | hgt₁
  · have hf : ContinuousAt (fun x : ℝ ↦ (5 - x) / (3 - x)) α :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by linarith)
    refine hf.congr ?_
    filter_upwards [Ioo_mem_nhds hα.1 hlt₁] with x hx
    exact (decayRate_of_le_five_thirds (le_of_lt hx.2)).symm
  · have hleft : ContinuousWithinAt decayRate (Iic (5 / 3)) (5 / 3) := by
      have hf : ContinuousWithinAt (fun x : ℝ ↦ (5 - x) / (3 - x)) (Iic (5 / 3)) (5 / 3) :=
        ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by norm_num)).continuousWithinAt
      refine hf.congr_of_eventuallyEq ?_ (decayRate_of_le_five_thirds le_rfl)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact decayRate_of_le_five_thirds hx
    have hright : ContinuousWithinAt decayRate (Ici (5 / 3)) (5 / 3) := by
      have hf : ContinuousWithinAt (fun x : ℝ ↦ (5 + x) / (1 + x)) (Ici (5 / 3)) (5 / 3) :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by norm_num)).continuousWithinAt
      have hval : decayRate (5 / 3) = (5 + (5 / 3 : ℝ)) / (1 + 5 / 3) := by
        rw [decayRate_five_thirds]
        norm_num
      refine hf.congr_of_eventuallyEq ?_ hval
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (5 / 3 : ℝ) < 3))] with x hx₁ hx₂
      rcases eq_or_lt_of_le hx₁ with rfl | hlt
      · exact hval
      · exact decayRate_of_five_thirds_lt_of_le_three hlt (le_of_lt hx₂)
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  · rcases lt_trichotomy α 3 with hlt₂ | rfl | hgt₂
    · have hf : ContinuousAt (fun x : ℝ ↦ (5 + x) / (1 + x)) α :=
        (continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by linarith)
      refine hf.congr ?_
      filter_upwards [Ioo_mem_nhds hgt₁ hlt₂] with x hx
      exact (decayRate_of_five_thirds_lt_of_le_three hx.1 (le_of_lt hx.2)).symm
    · have hleft : ContinuousWithinAt decayRate (Iic 3) 3 := by
        have hf : ContinuousWithinAt (fun x : ℝ ↦ (5 + x) / (1 + x)) (Iic 3) 3 :=
          ((continuousAt_const.add continuousAt_id).div
            (continuousAt_const.add continuousAt_id) (by norm_num)).continuousWithinAt
        have hval : decayRate 3 = (5 + (3 : ℝ)) / (1 + 3) := by
          rw [decayRate_three]
          norm_num
        refine hf.congr_of_eventuallyEq ?_ hval
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (5 / 3 : ℝ) < 3))] with x hx₁ hx₂
        exact decayRate_of_five_thirds_lt_of_le_three hx₂ hx₁
      have hright : ContinuousWithinAt decayRate (Ici 3) 3 := by
        have hf : ContinuousWithinAt (fun x : ℝ ↦ 4 / (x - 1)) (Ici 3) 3 :=
          (continuousAt_const.div
            (continuousAt_id.sub continuousAt_const) (by norm_num)).continuousWithinAt
        have hval : decayRate 3 = 4 / ((3 : ℝ) - 1) := by
          rw [decayRate_three]
          norm_num
        refine hf.congr_of_eventuallyEq ?_ hval
        filter_upwards [self_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact hval
        · exact decayRate_of_three_lt hlt
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
    · have hf : ContinuousAt (fun x : ℝ ↦ 4 / (x - 1)) α :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by linarith)
      refine hf.congr ?_
      filter_upwards [Ioo_mem_nhds hgt₂ hα.2] with x hx
      exact (decayRate_of_three_lt hx.1).symm

/-- The decay rate $\tau(\alpha)$ is continuous on $(0, 5)$. -/
theorem continuousOn_decayRate : ContinuousOn decayRate (Ioo 0 5) :=
  fun _ hα ↦ (continuousAt_decayRate hα).continuousWithinAt

/-- As $\alpha \to 0^+$, the decay rate converges to $\tau(0^+) = 5 / 3$. -/
theorem tendsto_decayRate_zero : Tendsto decayRate (𝓝[>] 0) (𝓝 (5 / 3)) := by
  have hlim : Tendsto (fun α : ℝ ↦ (5 - α) / (3 - α)) (𝓝[>] 0) (𝓝 (5 / 3)) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ (5 - α) / (3 - α)) 0 := by
      refine ContinuousAt.div ?_ ?_ (by norm_num)
      · exact continuousAt_const.sub continuousAt_id
      · exact continuousAt_const.sub continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 5 / 3 by norm_num)] with α hα
  exact (decayRate_of_le_five_thirds (le_of_lt hα.2)).symm

/-- As $\alpha \to 5^-$, the decay rate converges to $\tau(5^-) = 1$. -/
theorem tendsto_decayRate_five : Tendsto decayRate (𝓝[<] 5) (𝓝 1) := by
  have hlim : Tendsto (fun α : ℝ ↦ 4 / (α - 1)) (𝓝[<] 5) (𝓝 1) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ 4 / (α - 1)) 5 := by
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
      exact continuousAt_id.sub continuousAt_const
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  refine Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (show (3 : ℝ) < 5 by norm_num)] with α hα
  exact (decayRate_of_three_lt hα.1).symm

/-! ### Hardy-exponent admissibility and resolvent exponents (Section 5) -/

/-- Admissibility of a single Hardy-inequality weight exponent $\beta_0$ relative to $\alpha$
for controlling first-order derivatives from second-order derivatives. -/
@[expose] def IsFirstDerivHardyExponent (α β₀ : ℝ) : Prop :=
  -1 < β₀ ∧ (1 < α → α - 2 ≤ β₀) ∧ (α = 1 → β₀ = 0) ∧ (0 ≤ α → α < 1 → -1 < β₀)

theorem isFirstDerivHardyExponent_iff {α β₀ : ℝ} :
    IsFirstDerivHardyExponent α β₀ ↔
      -1 < β₀ ∧ (1 < α → α - 2 ≤ β₀) ∧ (α = 1 → β₀ = 0) ∧ (0 ≤ α → α < 1 → -1 < β₀) :=
  Iff.rfl

/-- Admissibility of an iterated Hardy-inequality exponent pair $(\beta_1, \beta_2)$ relative to
$\alpha$ for controlling zero-order and first-order derivatives from second-order derivatives. -/
@[expose] def IsHardyExponentPair (α β₁ β₂ : ℝ) : Prop :=
  -1 < β₁ ∧ -1 < β₂ ∧
    (1 < α → α - 2 ≤ β₂) ∧ (α = 1 → β₂ = 0) ∧ (0 ≤ α → α < 1 → -1 < β₂) ∧
    (1 < β₂ → β₂ - 2 ≤ β₁) ∧ (β₂ = 1 → β₁ = 0) ∧ (0 ≤ β₂ → β₂ < 1 → -1 < β₁)

theorem isHardyExponentPair_iff {α β₁ β₂ : ℝ} :
    IsHardyExponentPair α β₁ β₂ ↔
      -1 < β₁ ∧ -1 < β₂ ∧
        (1 < α → α - 2 ≤ β₂) ∧ (α = 1 → β₂ = 0) ∧ (0 ≤ α → α < 1 → -1 < β₂) ∧
        (1 < β₂ → β₂ - 2 ≤ β₁) ∧ (β₂ = 1 → β₁ = 0) ∧ (0 ≤ β₂ → β₂ < 1 → -1 < β₁) :=
  Iff.rfl

/-- Admissibility of the localization scale exponent $\delta$ guaranteeing normal convergence of
the Neumann/Volterra series. -/
@[expose] def IsValidDelta (α δ : ℝ) : Prop :=
  (α / (α + 2) < δ ∧ δ < 1 / α ∧ 0 < α ∧ α < 2) ∨ (1 / 2 < δ ∧ 1 / α ≤ δ)

theorem isValidDelta_iff {α δ : ℝ} :
    IsValidDelta α δ ↔
      (α / (α + 2) < δ ∧ δ < 1 / α ∧ 0 < α ∧ α < 2) ∨ (1 / 2 < δ ∧ 1 / α ≤ δ) :=
  Iff.rfl

/-- The boundary-value exponent $p_0$ controlling $|v_{2,n}(\xi_n)|$, $|v'_{2,n}(\xi_n)|$,
$|M_n(\xi_n)|$, and $|M'_n(\xi_n)|$ at the interior matching point $\xi_n$. -/
@[expose] noncomputable def pZero (α δ β₀ β' γ : ℝ) : ℝ :=
  max (δ / 2 * (1 + β') - γ / 2)
    (max (δ / 2 * (1 + β₀) - γ / 2)
      (max (δ / 2 * (α + 1) - γ / 2 - 1)
        (max (δ / 2 * (1 - α) - γ / 2)
          (max (δ / 2 * (α + 3) - γ / 2 - 1)
            (max (δ / 2 * (3 - α) - γ / 2)
              (max (δ / 2 * (β' - 1) - γ / 2 + 1)
                (-(γ + δ / 2))))))))

theorem pZero_def (α δ β₀ β' γ : ℝ) :
    pZero α δ β₀ β' γ =
      max (δ / 2 * (1 + β') - γ / 2)
        (max (δ / 2 * (1 + β₀) - γ / 2)
          (max (δ / 2 * (α + 1) - γ / 2 - 1)
            (max (δ / 2 * (1 - α) - γ / 2)
              (max (δ / 2 * (α + 3) - γ / 2 - 1)
                (max (δ / 2 * (3 - α) - γ / 2)
                  (max (δ / 2 * (β' - 1) - γ / 2 + 1)
                    (-(γ + δ / 2)))))))) :=
  rfl

/-- Characterization of `pZero α δ β₀ β' γ ≤ 0` as the conjunction of its eight branch bounds. -/
theorem pZero_le_zero_iff {α δ β₀ β' γ : ℝ} :
    pZero α δ β₀ β' γ ≤ 0 ↔
      δ / 2 * (1 + β') - γ / 2 ≤ 0 ∧
      δ / 2 * (1 + β₀) - γ / 2 ≤ 0 ∧
      δ / 2 * (α + 1) - γ / 2 - 1 ≤ 0 ∧
      δ / 2 * (1 - α) - γ / 2 ≤ 0 ∧
      δ / 2 * (α + 3) - γ / 2 - 1 ≤ 0 ∧
      δ / 2 * (3 - α) - γ / 2 ≤ 0 ∧
      δ / 2 * (β' - 1) - γ / 2 + 1 ≤ 0 ∧
      -(γ + δ / 2) ≤ 0 := by
  simp only [pZero_def, max_le_iff]

/-- The main Volterra-iteration exponent $p$ controlling $\max_{x \in [0, \xi_n]} |z_{n,0}^\pm(x)|$,
branching on $\alpha \delta \ge 1$ versus $\alpha \delta < 1$. -/
@[expose] noncomputable def pMain (α δ β₀ β' β γ : ℝ) : ℝ :=
  let p₀ := pZero α δ β₀ β' γ
  if 1 ≤ α * δ then
    max p₀
      (max (1 - 7 / 2 * δ - γ)
        (max (-3 / 2 * δ - γ)
          (max (1 - (3 - β) / 2 * δ - γ / 2)
            (1 - 2 * δ + p₀))))
  else
    max p₀
      (max (1 - (1 + δ) / (1 + α) - 5 / 2 * δ - γ)
        (max (-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ)
          (max (1 - (1 + δ) / (1 + α) - 2 * δ + p₀)
            (1 - (3 - β) / 2 * δ - γ / 2))))

theorem pMain_def (α δ β₀ β' β γ : ℝ) :
    pMain α δ β₀ β' β γ =
      let p₀ := pZero α δ β₀ β' γ
      if 1 ≤ α * δ then
        max p₀
          (max (1 - 7 / 2 * δ - γ)
            (max (-3 / 2 * δ - γ)
              (max (1 - (3 - β) / 2 * δ - γ / 2)
                (1 - 2 * δ + p₀))))
      else
        max p₀
          (max (1 - (1 + δ) / (1 + α) - 5 / 2 * δ - γ)
            (max (-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ)
              (max (1 - (1 + δ) / (1 + α) - 2 * δ + p₀)
                (1 - (3 - β) / 2 * δ - γ / 2)))) :=
  rfl

@[simp]
theorem pMain_of_one_le_mul {α δ β₀ β' β γ : ℝ} (h : 1 ≤ α * δ) :
    pMain α δ β₀ β' β γ =
      max (pZero α δ β₀ β' γ)
        (max (1 - 7 / 2 * δ - γ)
          (max (-3 / 2 * δ - γ)
            (max (1 - (3 - β) / 2 * δ - γ / 2)
              (1 - 2 * δ + pZero α δ β₀ β' γ)))) := by
  simp only [pMain_def, h, ↓reduceIte]

@[simp]
theorem pMain_of_mul_lt_one {α δ β₀ β' β γ : ℝ} (h : α * δ < 1) :
    pMain α δ β₀ β' β γ =
      max (pZero α δ β₀ β' γ)
        (max (1 - (1 + δ) / (1 + α) - 5 / 2 * δ - γ)
          (max (-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ)
            (max (1 - (1 + δ) / (1 + α) - 2 * δ + pZero α δ β₀ β' γ)
              (1 - (3 - β) / 2 * δ - γ / 2)))) := by
  have h' : ¬ 1 ≤ α * δ := not_le.mpr h
  simp only [pMain_def, h', ↓reduceIte]

/-- Full admissibility predicate for the exponent tuple $(\gamma, \delta, \beta_0, \beta', \beta'',
\beta, \overline{\beta})$ in the resolvent-exponent optimization problem. -/
@[expose] def IsAdmissibleParams (α γ δ β₀ β' β'' β βBar : ℝ) : Prop :=
  0 < γ ∧ 0 < δ ∧ IsValidDelta α δ ∧ -1 < β ∧ β < 1 ∧
    IsFirstDerivHardyExponent α β₀ ∧
    IsHardyExponentPair α β' β'' ∧
    IsHardyExponentPair α β βBar ∧
    pZero α δ β₀ β' γ ≤ 0 ∧
    pMain α δ β₀ β' β γ ≤ 0 ∧
    α * δ / 2 - γ / 2 - 1 ≤ 0 ∧
    1 - (1 - β) / 2 * δ - γ / 2 ≤ 0

theorem isAdmissibleParams_iff {α γ δ β₀ β' β'' β βBar : ℝ} :
    IsAdmissibleParams α γ δ β₀ β' β'' β βBar ↔
      0 < γ ∧ 0 < δ ∧ IsValidDelta α δ ∧ -1 < β ∧ β < 1 ∧
        IsFirstDerivHardyExponent α β₀ ∧
        IsHardyExponentPair α β' β'' ∧
        IsHardyExponentPair α β βBar ∧
        pZero α δ β₀ β' γ ≤ 0 ∧
        pMain α δ β₀ β' β γ ≤ 0 ∧
        α * δ / 2 - γ / 2 - 1 ≤ 0 ∧
        1 - (1 - β) / 2 * δ - γ / 2 ≤ 0 :=
  Iff.rfl

/-! ### Helper reduction for $p \le 0$ and case-by-case witness constructions -/

private lemma pMain_le_zero_of_pZero_le_zero
    {α δ β₀ β' β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ)
    (hΔ : IsValidDelta α δ) (hp₀ : pZero α δ β₀ β' γ ≤ 0)
    (hβγ : 1 - (1 - β) / 2 * δ - γ / 2 ≤ 0) :
    pMain α δ β₀ β' β γ ≤ 0 := by
  have hlast : 1 - (3 - β) / 2 * δ - γ / 2 ≤ 0 := by linarith
  by_cases hmul : 1 ≤ α * δ
  · have hδ_half : 1 / 2 < δ := by
      rcases hΔ with ⟨_, hδ_lt, _, _⟩ | ⟨hδ_half, _⟩
      · have : α * δ < 1 := (lt_div_iff₀' hα).mp hδ_lt
        linarith
      · exact hδ_half
    rw [pMain_of_one_le_mul hmul]
    simp only [max_le_iff]
    refine ⟨hp₀, ?_, ?_, hlast, ?_⟩ <;> linarith
  · push Not at hmul
    have hδ_low : α / (α + 2) < δ := by
      rcases hΔ with ⟨hlow, _, _, _⟩ | ⟨_, hge⟩
      · exact hlow
      · have : 1 ≤ α * δ := (div_le_iff₀' hα).mp hge
        linarith
    have h1a : 0 < 1 + α := by linarith
    have hfrac : 1 - (1 + δ) / (1 + α) < δ := by
      have hαδ : α < δ * (α + 2) := (div_lt_iff₀ (by linarith)).mp hδ_low
      have hdiv : 1 - δ < (1 + δ) / (1 + α) := by
        rw [lt_div_iff₀ h1a]
        nlinarith
      linarith
    have hneg : -(2 + δ) / (2 * (1 + 2 * α)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [pMain_of_mul_lt_one hmul]
    simp only [max_le_iff]
    refine ⟨hp₀, ?_, ?_, ?_, hlast⟩ <;> linarith

private lemma isFirstDerivHardyExponent_sub_two {α : ℝ} (hα : 1 < α) :
    IsFirstDerivHardyExponent α (α - 2) :=
  ⟨by linarith, fun _ ↦ le_rfl, fun h ↦ by linarith, fun _ h ↦ by linarith⟩

private lemma exists_beta_small {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ β : ℝ, -1 < β ∧ β < 1 ∧ (1 + β) * δ ≤ ε ∧ (1 + β) * δ ≤ δ := by
  refine ⟨min 0 (ε / δ - 1), ?_, lt_of_le_of_lt (min_le_left _ _) zero_lt_one, ?_, ?_⟩
  · rw [lt_min_iff]
    exact ⟨by norm_num, by linarith [div_pos hε hδ]⟩
  · exact (le_div_iff₀ hδ).mp (by linarith [min_le_right (0 : ℝ) (ε / δ - 1)])
  · have : 1 + min 0 (ε / δ - 1) ≤ 1 := by linarith [min_le_left (0 : ℝ) (ε / δ - 1)]
    nlinarith

private lemma mul_two_div_five_sub_le_two {α : ℝ} (hα₅ : α < 5) (c : ℝ) (hc : c ≤ 5 - α) :
    c * (2 / (5 - α)) ≤ 2 := by
  have h5α : 0 < 5 - α := by linarith
  rw [← mul_div_assoc, div_le_iff₀ h5α]
  linarith

private lemma exists_admissible_case12
    {α ε : ℝ} (hα₀ : 0 < α) (hα₅₃ : α < 5 / 3) (hε : 0 < ε) :
    ∃ δ β₀ β' β'' β βBar : ℝ,
      IsAdmissibleParams α (2 / decayRate α + ε) δ β₀ β' β'' β βBar ∧
      pZero α δ β₀ β' (2 / decayRate α + ε) < 0 ∧
      (1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ) := by
  have hτ : decayRate α = (5 - α) / (3 - α) := decayRate_of_le_five_thirds (le_of_lt hα₅₃)
  have h5α : 0 < 5 - α := by linarith
  have h3α : 0 < 3 - α := by linarith
  set γ : ℝ := 2 / decayRate α + ε
  have hγ_eq : γ = 2 * (3 - α) / (5 - α) + ε := by
    dsimp [γ]
    rw [hτ, div_div_eq_mul_div]
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  set δ : ℝ := 2 / (5 - α)
  have hδ_pos : 0 < δ := by positivity
  have hwkb : (1 + α) / (4 + α) < δ := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by linarith) h5α]; nlinarith [sq_nonneg (α - 1)]
  have hΔ : IsValidDelta α δ := by
    left
    refine ⟨?_, ?_, hα₀, by linarith⟩
    · dsimp [δ]; rw [div_lt_div_iff₀ (by linarith) h5α]; nlinarith [sq_nonneg (α - 3 / 2)]
    · dsimp [δ]; rw [div_lt_div_iff₀ h5α hα₀]; linarith
  rcases exists_beta_small hδ_pos (half_pos hε) with ⟨β, hβ_gt, hβ_lt, hβδ_le_ε, hβδ_le_δ⟩
  have hδ_lt_γ : δ < γ := by
    rw [hγ_eq]
    have h2 : 2 / (5 - α) < 2 * (3 - α) / (5 - α) :=
      div_lt_div_of_pos_right (by linarith) h5α
    linarith
  have hγδ_eq : γ + 2 * δ - 2 = ε := by rw [hγ_eq]; dsimp [δ]; field_simp; ring
  have hβγ : 1 - (1 - β) / 2 * δ - γ / 2 ≤ 0 := by linarith
  have h6 : (3 - α) * δ ≤ γ - ε := by
    rw [hγ_eq]; dsimp [δ]; linarith [show (3 - α) * (2 / (5 - α)) = 2 * (3 - α) / (5 - α) by ring]
  have h3 : (α + 1) * δ - 2 ≤ 0 :=
    sub_nonpos.mpr (mul_two_div_five_sub_le_two (by linarith) (α + 1) (by linarith))
  have hαδ : α * δ / 2 - γ / 2 - 1 ≤ 0 := by
    have h := mul_two_div_five_sub_le_two (by linarith) α (by linarith)
    dsimp [δ]
    linarith
  have h7_lt : (β - 1) * δ + 2 < γ := by
    linarith [show (β - 1) * δ + 2 = (1 + β) * δ + 2 - 2 * δ by ring]
  by_cases hα₁ : α ≤ 1
  · refine ⟨δ, if α = 1 then 0 else -1 / 2, β, 0, β, 0, ?_, ?_, Or.inr hwkb⟩
    · have hβ₀ : IsFirstDerivHardyExponent α (if α = 1 then 0 else -1 / 2) := by
        split_ifs with heq
        · simp [heq, isFirstDerivHardyExponent_iff]
        · refine ⟨by norm_num, fun h ↦ by linarith, fun h ↦ absurd h heq, fun _ _ ↦ by norm_num⟩
      have hβpair : IsHardyExponentPair α β 0 :=
        ⟨hβ_gt, by norm_num, fun h ↦ by linarith, fun _ ↦ rfl, fun _ _ ↦ by norm_num,
          fun h ↦ by norm_num at h, fun h ↦ by norm_num at h, fun _ _ ↦ hβ_gt⟩
      have h5 : (α + 3) * δ - 2 ≤ 0 :=
        sub_nonpos.mpr (mul_two_div_five_sub_le_two (by linarith) (α + 3) (by linarith))
      have hp₀ : pZero α δ (if α = 1 then 0 else -1 / 2) β γ ≤ 0 := by
        rw [pZero_le_zero_iff]
        refine ⟨by linarith, ?_, by linarith, ?_, by linarith,
          by linarith, by linarith, by linarith⟩
        · split_ifs <;> linarith
        · have : (1 - α) * δ ≤ (3 - α) * δ := by nlinarith
          linarith
      exact ⟨hγ_pos, hδ_pos, hΔ, hβ_gt, hβ_lt, hβ₀, hβpair, hβpair, hp₀,
        pMain_le_zero_of_pZero_le_zero hα₀ hγ_pos hδ_pos hΔ hp₀ hβγ, hαδ, hβγ⟩
    · have h5 : (α + 3) * δ - 2 ≤ 0 :=
        sub_nonpos.mpr (mul_two_div_five_sub_le_two (by linarith) (α + 3) (by linarith))
      simp only [pZero_def, max_lt_iff]
      refine ⟨by linarith, ?_, by linarith, ?_, by linarith, by linarith, by linarith, by linarith⟩
      · split_ifs <;> linarith
      · have : (1 - α) * δ ≤ (3 - α) * δ := by nlinarith
        linarith
  · push Not at hα₁
    refine ⟨δ, α - 2, β, α - 2, β, α - 2, ?_, ?_, Or.inr hwkb⟩
    · have hβ₀ := isFirstDerivHardyExponent_sub_two hα₁
      have hβpair : IsHardyExponentPair α β (α - 2) :=
        ⟨hβ_gt, by linarith, fun _ ↦ le_rfl, fun h ↦ by linarith, fun _ h ↦ by linarith,
          fun h ↦ by linarith, fun h ↦ by linarith, fun h _ ↦ by linarith⟩
      have hp₀ : pZero α δ (α - 2) β γ ≤ 0 := by
        rw [pZero_le_zero_iff]
        refine ⟨by linarith, ?_, by linarith, ?_, ?_, by linarith, by linarith, by linarith⟩
        · have : (1 + (α - 2)) * δ ≤ (3 - α) * δ := by nlinarith
          linarith
        · have : (1 - α) * δ ≤ 0 := by nlinarith
          linarith
        · have : (α + 3) * δ - 2 ≤ (3 - α) * δ := by
            dsimp [δ]; rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ h5α]
            have : ((3 - α) * (2 / (5 - α)) + 2) * (5 - α) = 16 - 4 * α := by field_simp; ring
            linarith
          linarith
      exact ⟨hγ_pos, hδ_pos, hΔ, hβ_gt, hβ_lt, hβ₀, hβpair, hβpair, hp₀,
        pMain_le_zero_of_pZero_le_zero hα₀ hγ_pos hδ_pos hΔ hp₀ hβγ, hαδ, hβγ⟩
    · simp only [pZero_def, max_lt_iff]
      refine ⟨by linarith, ?_, by linarith, ?_, ?_, by linarith, by linarith, by linarith⟩
      · have : (1 + (α - 2)) * δ ≤ (3 - α) * δ := by nlinarith
        linarith
      · have : (1 - α) * δ ≤ 0 := by nlinarith
        linarith
      · have : (α + 3) * δ - 2 ≤ (3 - α) * δ := by
          dsimp [δ]; rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ h5α]
          have : ((3 - α) * (2 / (5 - α)) + 2) * (5 - α) = 16 - 4 * α := by field_simp; ring
          linarith
        linarith

private lemma exists_admissible_case3
    {α ε : ℝ} (hα₅₃ : 5 / 3 ≤ α) (hα₃ : α ≤ 3) (hε : 0 < ε) :
    ∃ δ β₀ β' β'' β βBar : ℝ,
      IsAdmissibleParams α (2 / decayRate α + ε) δ β₀ β' β'' β βBar ∧
      pZero α δ β₀ β' (2 / decayRate α + ε) < 0 ∧
      (1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ) := by
  have hα₀ : 0 < α := by linarith
  have h5α : 0 < 5 + α := by linarith
  have h1α : 0 < 1 + α := by linarith
  have h3α : 0 < α + 3 := by linarith
  have hτ : decayRate α = (5 + α) / (1 + α) := by
    rcases eq_or_lt_of_le hα₅₃ with rfl | hgt
    · rw [decayRate_five_thirds]; norm_num
    · exact decayRate_of_five_thirds_lt_of_le_three hgt hα₃
  set γ : ℝ := 2 / decayRate α + ε
  have hγ_eq : γ = 2 * (1 + α) / (5 + α) + ε := by dsimp [γ]; rw [hτ, div_div_eq_mul_div]
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  set δ : ℝ := 4 / (5 + α) + ε / (2 * (α + 3))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : 1 / 2 < δ := by
    dsimp [δ]
    have h1 : (1 : ℝ) / 2 ≤ 4 / (5 + α) := by rw [div_le_div_iff₀ (by norm_num) h5α]; linarith
    have h2 : 0 < ε / (2 * (α + 3)) := by positivity
    linarith
  have hwkb : 1 ≤ α * δ := by
    have h1 : 1 ≤ α * (4 / (5 + α)) := by rw [← mul_div_assoc, one_le_div h5α]; linarith
    have h2 : 0 ≤ α * (ε / (2 * (α + 3))) := by positivity
    dsimp [δ]; linarith
  have hΔ : IsValidDelta α δ := by
    right; refine ⟨hδ_half, ?_⟩; dsimp [δ]
    have h1 : 1 / α ≤ 4 / (5 + α) := by rw [div_le_div_iff₀ hα₀ h5α]; linarith
    have h2 : 0 < ε / (2 * (α + 3)) := by positivity
    linarith
  rcases exists_beta_small hδ_pos (half_pos hε) with ⟨β, hβ_gt, hβ_lt, hβδ_le_ε, _⟩
  have hγδ_gt : ε ≤ γ + 2 * δ - 2 := by
    rw [hγ_eq]; dsimp [δ]
    have hid : 2 * (1 + α) / (5 + α) + 2 * (4 / (5 + α)) - 2 = 0 := by field_simp; ring
    have hnonneg : 0 ≤ 2 * (ε / (2 * (α + 3))) := by positivity
    linarith
  have hβγ : 1 - (1 - β) / 2 * δ - γ / 2 ≤ 0 := by linarith
  have h5_strict : (α + 3) * δ - 2 ≤ γ - ε / 2 := by
    rw [hγ_eq]; dsimp [δ]
    have hid : (α + 3) * (4 / (5 + α) + ε / (2 * (α + 3))) - 2 =
        2 * (1 + α) / (5 + α) + ε / 2 := by field_simp; ring
    linarith
  have h6_strict : (3 - α) * δ ≤ γ - ε / 2 := by
    rw [hγ_eq]; dsimp [δ]
    have hpart1 : (3 - α) * (4 / (5 + α)) ≤ 2 * (1 + α) / (5 + α) := by
      rw [show (3 - α) * (4 / (5 + α)) = 4 * (3 - α) / (5 + α) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h5α)
    have hpart2 : (3 - α) * (ε / (2 * (α + 3))) ≤ ε / 2 := by
      have : (3 - α) * (ε / (2 * (α + 3))) ≤ (α + 3) * (ε / (2 * (α + 3))) := by
        gcongr; linarith
      have hid : (α + 3) * (ε / (2 * (α + 3))) = ε / 2 := by field_simp
      linarith
    have hmul : (3 - α) * (4 / (5 + α) + ε / (2 * (α + 3))) =
        (3 - α) * (4 / (5 + α)) + (3 - α) * (ε / (2 * (α + 3))) := by ring
    linarith
  have h1_lt : (1 + β) * δ < γ := by
    have : ε ≤ γ := by rw [hγ_eq]; linarith [show (0 : ℝ) ≤ 2 * (1 + α) / (5 + α) by positivity]
    linarith
  have h2_lt : (1 + (α - 2)) * δ < γ := by
    have : (1 + (α - 2)) * δ ≤ (α + 3) * δ - 2 := by linarith
    linarith
  have h3_lt : (α + 1) * δ - 2 < γ := by
    have : (α + 1) * δ - 2 ≤ (α + 3) * δ - 2 := by nlinarith
    linarith
  have h4_lt : (1 - α) * δ < γ := by
    have : (1 - α) * δ ≤ 0 := by nlinarith
    linarith
  have h7_lt : (β - 1) * δ + 2 < γ := by
    have h1_ge : ε ≤ γ := by
      rw [hγ_eq]; linarith [show (0 : ℝ) ≤ 2 * (1 + α) / (5 + α) by positivity]
    linarith [show (β - 1) * δ + 2 = (1 + β) * δ + 2 - 2 * δ by ring]
  set β₂ : ℝ := (3 + β) / 2
  refine ⟨δ, α - 2, β, β₂, β, β₂, ?_, ?_, Or.inl hwkb⟩
  · have hβpair : IsHardyExponentPair α β β₂ := by
      dsimp [β₂]
      refine ⟨hβ_gt, by linarith, fun _ ↦ by linarith, fun h ↦ by linarith, fun _ h ↦ by linarith,
        fun _ ↦ by linarith, fun h ↦ by linarith, fun _ h ↦ by linarith⟩
    have hp₀ : pZero α δ (α - 2) β γ ≤ 0 := by
      rw [pZero_le_zero_iff]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
    have hαδ : α * δ / 2 - γ / 2 - 1 ≤ 0 := by
      have : α * δ - 2 ≤ (α + 3) * δ - 2 := by nlinarith
      linarith
    exact ⟨hγ_pos, hδ_pos, hΔ, hβ_gt, hβ_lt, isFirstDerivHardyExponent_sub_two (by linarith),
      hβpair, hβpair, hp₀, pMain_le_zero_of_pZero_le_zero hα₀ hγ_pos hδ_pos hΔ hp₀ hβγ, hαδ, hβγ⟩
  · simp only [pZero_def, max_lt_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

private lemma exists_admissible_case4
    {α ε : ℝ} (hα₃ : 3 < α) (hα₅ : α < 5) (hε : 0 < ε) :
    ∃ δ β₀ β' β'' β βBar : ℝ,
      IsAdmissibleParams α (2 / decayRate α + ε) δ β₀ β' β'' β βBar ∧
      pZero α δ β₀ β' (2 / decayRate α + ε) < 0 ∧
      (1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ) := by
  have hα₀ : 0 < α := by linarith
  have h3α : 0 < α + 3 := by linarith
  have hτ : decayRate α = 4 / (α - 1) := decayRate_of_three_lt hα₃
  set γ : ℝ := 2 / decayRate α + ε
  have hγ_eq : γ = (α - 1) / 2 + ε := by dsimp [γ]; rw [hτ]; field_simp; ring
  have hγ_pos : 0 < γ := by rw [hγ_eq]; linarith
  set δ : ℝ := 1 / 2 + ε / (2 * (α + 3))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : 1 / 2 < δ := by
    dsimp [δ]; linarith [show (0 : ℝ) < ε / (2 * (α + 3)) by positivity]
  have hΔ : IsValidDelta α δ := by
    right; refine ⟨hδ_half, ?_⟩
    have : 1 / α ≤ 1 / 2 := by rw [div_le_div_iff₀ hα₀ (by norm_num)]; linarith
    linarith
  have h5_strict : (α + 3) * δ - 2 ≤ γ - ε / 2 := by
    rw [hγ_eq]; dsimp [δ]; field_simp; ring_nf; rfl
  have h7_lt : (α - 4 - 1) * δ + 2 < γ := by
    rw [hγ_eq]; dsimp [δ]
    have hid : (α - 4 - 1) * (1 / 2 + ε / (2 * (α + 3))) + 2 =
        (α - 1) / 2 + (α - 5) * (ε / (2 * (α + 3))) := by field_simp; ring
    have hneg : (α - 5) * (ε / (2 * (α + 3))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  refine ⟨δ, α - 2, α - 4, α - 2, α - 4, α - 2, ?_, ?_, Or.inl (by nlinarith)⟩
  · have hβpair : IsHardyExponentPair α (α - 4) (α - 2) :=
      ⟨by linarith, by linarith, fun _ ↦ le_rfl, fun h ↦ by linarith, fun _ h ↦ by linarith,
        fun _ ↦ by linarith, fun h ↦ by linarith, fun _ h ↦ by linarith⟩
    have hp₀ : pZero α δ (α - 2) (α - 4) γ ≤ 0 := by
      rw [pZero_le_zero_iff]
      refine ⟨?_, ?_, ?_, ?_, by linarith, ?_, by linarith, by linarith⟩
      · have : (1 + (α - 4)) * δ ≤ (α + 3) * δ - 2 := by linarith
        linarith
      · have : (1 + (α - 2)) * δ ≤ (α + 3) * δ - 2 := by linarith
        linarith
      · have : (α + 1) * δ - 2 ≤ (α + 3) * δ - 2 := by nlinarith
        linarith
      · have : (1 - α) * δ ≤ 0 := by nlinarith
        linarith
      · have : (3 - α) * δ ≤ 0 := by nlinarith
        linarith
    have hβγ : 1 - (1 - (α - 4)) / 2 * δ - γ / 2 ≤ 0 := by linarith
    have hαδ : α * δ / 2 - γ / 2 - 1 ≤ 0 := by
      have : α * δ - 2 ≤ (α + 3) * δ - 2 := by nlinarith
      linarith
    exact ⟨hγ_pos, hδ_pos, hΔ, by linarith, by linarith,
      isFirstDerivHardyExponent_sub_two (by linarith), hβpair, hβpair, hp₀,
      pMain_le_zero_of_pZero_le_zero hα₀ hγ_pos hδ_pos hΔ hp₀ hβγ, hαδ, hβγ⟩
  · simp only [pZero_def, max_lt_iff]
    refine ⟨?_, ?_, ?_, ?_, by linarith, ?_, by linarith, by linarith⟩
    · have : (1 + (α - 4)) * δ ≤ (α + 3) * δ - 2 := by linarith
      linarith
    · have : (1 + (α - 2)) * δ ≤ (α + 3) * δ - 2 := by linarith
      linarith
    · have : (α + 1) * δ - 2 ≤ (α + 3) * δ - 2 := by nlinarith
      linarith
    · have : (1 - α) * δ ≤ 0 := by nlinarith
      linarith
    · have : (3 - α) * δ ≤ 0 := by nlinarith
      linarith

/-! ### Main theorems of Section 5: optimal resolvent-exponent admissibility -/

/-- Strict admissibility witness for $\gamma = 2 / \tau(\alpha) + \varepsilon$ ($\varepsilon > 0$):
in addition to `IsAdmissibleParams`, the boundary-value exponent $p_0$ is strictly negative and
$\delta$ satisfies the WKB localization condition $\alpha \delta \ge 1$ or
$\delta > (1 + \alpha) / (4 + \alpha)$. -/
theorem exists_isAdmissibleParams_strict_of_gt
    {α ε : ℝ} (hα : α ∈ Ioo 0 5) (hε : 0 < ε) :
    ∃ δ β₀ β' β'' β βBar : ℝ,
      IsAdmissibleParams α (2 / decayRate α + ε) δ β₀ β' β'' β βBar ∧
      pZero α δ β₀ β' (2 / decayRate α + ε) < 0 ∧
      (1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ) := by
  rcases hα with ⟨hα₀, hα₅⟩
  by_cases h₁ : α < 5 / 3
  · exact exists_admissible_case12 hα₀ h₁ hε
  · push Not at h₁
    by_cases h₂ : α ≤ 3
    · exact exists_admissible_case3 h₁ h₂ hε
    · push Not at h₂
      exact exists_admissible_case4 h₂ hα₅ hε

/-- For every $\alpha \in (0, 5)$ and every $\varepsilon > 0$, setting
$\gamma = 2 / \tau(\alpha) + \varepsilon$ admits parameters
$(\delta, \beta_0, \beta', \beta'', \beta, \overline{\beta})$ satisfying all resolvent-estimate
and Hardy-exponent constraints. -/
theorem exists_isAdmissibleParams_of_gt
    {α ε : ℝ} (hα : α ∈ Ioo 0 5) (hε : 0 < ε) :
    ∃ δ β₀ β' β'' β βBar : ℝ,
      IsAdmissibleParams α (2 / decayRate α + ε) δ β₀ β' β'' β βBar := by
  obtain ⟨δ, β₀, β', β'', β, βBar, hparam, _, _⟩ :=
    exists_isAdmissibleParams_strict_of_gt hα hε
  exact ⟨δ, β₀, β', β'', β, βBar, hparam⟩

/-- Conversely, for every $\alpha \in (0, 5)$, any admissible parameter tuple satisfies
$\gamma \ge 2 / \tau(\alpha)$, establishing that $2 / \tau(\alpha)$ is the sharp infimum of
feasible resolvent exponents. -/
theorem two_div_decayRate_le_of_isAdmissibleParams
    {α γ δ β₀ β' β'' β βBar : ℝ} (hα : α ∈ Ioo 0 5)
    (h : IsAdmissibleParams α γ δ β₀ β' β'' β βBar) :
    2 / decayRate α ≤ γ := by
  rcases hα with ⟨hα₀, hα₅⟩
  rcases h with ⟨_, hδ, hΔ, hβ₁, _, _, _, _, hp₀, _, _, hβγ⟩
  rw [pZero_le_zero_iff] at hp₀
  rcases hp₀ with ⟨_, _, _, _, h5, h6, _, _⟩
  have h_low : 2 - 2 * δ ≤ γ := by nlinarith
  by_cases h₁ : α ≤ 5 / 3
  · rw [decayRate_of_le_five_thirds h₁, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · push Not at h₁
    by_cases h₂ : α ≤ 3
    · rw [decayRate_of_five_thirds_lt_of_le_three h₁ h₂, div_div_eq_mul_div,
        div_le_iff₀ (by linarith)]
      nlinarith
    · push Not at h₂
      rw [decayRate_of_three_lt h₂, div_div_eq_mul_div]
      have hδ_half : 1 / 2 < δ := by
        rcases hΔ with ⟨_, _, _, hα₂⟩ | ⟨hδ_half, _⟩
        · linarith
        · exact hδ_half
      nlinarith

end

end Papers.arxiv_2111_06431
