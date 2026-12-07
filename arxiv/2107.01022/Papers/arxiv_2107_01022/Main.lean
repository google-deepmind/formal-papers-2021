module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "My last fixed point
   theorem", arXiv:2107.01022 (v3), https://arxiv.org/abs/2107.01022. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.MetricSpace.FeltMetric

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# My Last Fixed Point Theorem (`arXiv:2107.01022v3`)

Formalization of Lech Pasicki, *"My last fixed point theorem"* (`arXiv:2107.01022v3`).
Building on the felt metric space foundation in `PaperLib.Topology.MetricSpace.FeltMetric`
(Pasicki, *Topology Appl.* 282 (2020), Definition 6.1), this module establishes the equivalence of
Pasicki's two weak contractive conditions `(2)` and `(3)`, nonexpansiveness at positive felt
distances, $0$-Cauchyness and $0$-convergence of asymptotically regular Picard iterates in
$0$-complete felt metric spaces, Pasicki's main fixed-point theorem, the Banach contraction
specialization, and non-degenerate concrete witnesses on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2107_01022.PasickiCond2`, `Papers.arxiv_2107_01022.PasickiCond3`,
  `Papers.arxiv_2107_01022.pasickiCond2_iff_pasickiCond3`: Pasicki's contractive conditions
  `(2)` and `(3)` and their equivalence.
* `Papers.arxiv_2107_01022.feltDist_le_of_pasickiCond3`,
  `Papers.arxiv_2107_01022.feltDist_le_of_pasickiCond2`: nonexpansiveness of self-maps
  satisfying `(2)` or `(3)` on pairs with positive felt distance.
* `Papers.arxiv_2107_01022.isZeroCauchySeq_iterate_of_pasickiCond3`,
  `Papers.arxiv_2107_01022.exists_tendsto_feltDist_zero_of_pasickiCond3`: $0$-Cauchy property
  and $0$-convergence of asymptotically regular Picard orbits in $0$-complete felt metric spaces.
* `Papers.arxiv_2107_01022.tendsto_abs_feltDist_iterate_sub_zero`: continuity identity along a
  $0$-convergent Picard orbit.
* `Papers.arxiv_2107_01022.pasicki_fixed_point`,
  `Papers.arxiv_2107_01022.pasicki_fixed_point_of_cond2`,
  `Papers.arxiv_2107_01022.pasicki_fixed_point_of_cond3`: Pasicki's fixed-point theorem on
  $0$-complete felt metric spaces.
* `Papers.arxiv_2107_01022.pasickiCond3_of_contraction`,
  `Papers.arxiv_2107_01022.banach_fixed_point_feltMetric`,
  `Papers.arxiv_2107_01022.banach_fixed_point_feltMetric_iterate`: Banach contraction corollary
  on $0$-complete felt metric spaces.
* `Papers.arxiv_2107_01022.nonBanachContractionReal`,
  `Papers.arxiv_2107_01022.pasickiCond3_nonBanachContractionReal`,
  `Papers.arxiv_2107_01022.not_contraction_nonBanachContractionReal`,
  `Papers.arxiv_2107_01022.halfShiftedReal_fixed_point`: non-degenerate concrete witnesses on
  $\mathbb{R}$ confirming joint satisfiability of all main hypotheses.

## Source correspondence

* Definition 1 (`main.tex`, lines 58–77) — `Metric.FeltMetricSpace`,
  `Metric.FeltMetricSpace.ballTopologicalSpace`, `Metric.IsZeroCauchySeq`,
  `Metric.ZeroCompleteSpace`, `Metric.ZeroContinuousAt`, `Metric.ZeroContinuous` (imported from
  `PaperLib.Topology.MetricSpace.FeltMetric`).
* Equation (2) (`main.tex`, lines 79–85) — `Papers.arxiv_2107_01022.PasickiCond2`,
  `Papers.arxiv_2107_01022.pasickiCond2_def`, `Papers.arxiv_2107_01022.pasickiCond2_iff`.
* Equation (3) (`main.tex`, lines 92–98) — `Papers.arxiv_2107_01022.PasickiCond3`,
  `Papers.arxiv_2107_01022.pasickiCond3_def`, `Papers.arxiv_2107_01022.pasickiCond3_iff`.
* Theorem 2 (`main.tex`, lines 88–115) —
  `Papers.arxiv_2107_01022.pasickiCond2_iff_pasickiCond3`,
  `Papers.arxiv_2107_01022.feltDist_le_of_pasickiCond3`,
  `Papers.arxiv_2107_01022.feltDist_le_of_pasickiCond2`,
  `Papers.arxiv_2107_01022.isZeroCauchySeq_iterate_of_pasickiCond3`,
  `Papers.arxiv_2107_01022.exists_tendsto_feltDist_zero_of_pasickiCond3`,
  `Papers.arxiv_2107_01022.tendsto_abs_feltDist_iterate_sub_zero`,
  `Papers.arxiv_2107_01022.pasicki_fixed_point`,
  `Papers.arxiv_2107_01022.pasicki_fixed_point_of_cond2`,
  `Papers.arxiv_2107_01022.pasicki_fixed_point_of_cond3`.
* Equation (4) (`main.tex`, lines 107–110) —
  `Papers.arxiv_2107_01022.tendsto_abs_feltDist_iterate_sub_zero`.
* Banach contraction remark (`main.tex`, lines 116–120) —
  `Papers.arxiv_2107_01022.pasickiCond3_of_contraction`,
  `Papers.arxiv_2107_01022.banach_fixed_point_feltMetric`,
  `Papers.arxiv_2107_01022.banach_fixed_point_feltMetric_iterate`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01022

open Metric Filter
open scoped Topology

section ContractiveConditions

variable {X : Type*} [FeltMetricSpace X]

/-- Pasicki's open-band contractive condition `(2)`: for every `α > 0` there exists `ε > 0` such
that `α - ε < feltDist y x < α + ε` implies `feltDist (f y) (f x) ≤ α`. -/
def PasickiCond2 (f : X → X) : Prop :=
  ∀ α > 0, ∃ ε > 0, ∀ x y : X,
    α - ε < feltDist y x → feltDist y x < α + ε → feltDist (f y) (f x) ≤ α

/-- Explicit equational unfolding of `PasickiCond2`. -/
lemma pasickiCond2_def (f : X → X) :
    PasickiCond2 f =
      (∀ α > 0, ∃ ε > 0, ∀ x y : X,
        α - ε < feltDist y x → feltDist y x < α + ε → feltDist (f y) (f x) ≤ α) :=
  rfl

/-- Characterization of `PasickiCond2`. -/
@[simp, grind =]
lemma pasickiCond2_iff {f : X → X} :
    PasickiCond2 f ↔
      ∀ α > 0, ∃ ε > 0, ∀ x y : X,
        α - ε < feltDist y x → feltDist y x < α + ε → feltDist (f y) (f x) ≤ α :=
  Iff.rfl

/-- Pasicki's half-open-band contractive condition `(3)`: for every `α > 0` there exists `ε > 0`
such that `α ≤ feltDist y x < α + ε` implies `feltDist (f y) (f x) ≤ α`. -/
def PasickiCond3 (f : X → X) : Prop :=
  ∀ α > 0, ∃ ε > 0, ∀ x y : X,
    α ≤ feltDist y x → feltDist y x < α + ε → feltDist (f y) (f x) ≤ α

/-- Explicit equational unfolding of `PasickiCond3`. -/
lemma pasickiCond3_def (f : X → X) :
    PasickiCond3 f =
      (∀ α > 0, ∃ ε > 0, ∀ x y : X,
        α ≤ feltDist y x → feltDist y x < α + ε → feltDist (f y) (f x) ≤ α) :=
  rfl

/-- Characterization of `PasickiCond3`. -/
@[simp, grind =]
lemma pasickiCond3_iff {f : X → X} :
    PasickiCond3 f ↔
      ∀ α > 0, ∃ ε > 0, ∀ x y : X,
        α ≤ feltDist y x → feltDist y x < α + ε → feltDist (f y) (f x) ≤ α :=
  Iff.rfl

/-- Any self-map satisfying `PasickiCond3` is nonexpansive on pairs with `0 < feltDist y x`. -/
theorem feltDist_le_of_pasickiCond3 {f : X → X} (hf : PasickiCond3 f) {x y : X}
    (hpos : 0 < feltDist y x) :
    feltDist (f y) (f x) ≤ feltDist y x := by
  obtain ⟨ε, hε, hcond⟩ := hf (feltDist y x) hpos
  exact hcond x y le_rfl (lt_add_of_pos_right _ hε)

/-- Equivalence of Pasicki's contractive conditions `(2)` and `(3)`. -/
theorem pasickiCond2_iff_pasickiCond3 {f : X → X} :
    PasickiCond2 f ↔ PasickiCond3 f := by
  constructor
  · intro h2 α hα
    obtain ⟨ε, hε, hcond⟩ := h2 α hα
    exact ⟨ε, hε, fun x y hle hlt ↦ hcond x y (by linarith) hlt⟩
  · intro h3 α hα
    obtain ⟨ε, hε, hcond⟩ := h3 α hα
    refine ⟨min ε (α / 2), lt_min hε (half_pos hα), fun x y hgt hlt ↦ ?_⟩
    by_cases hge : α ≤ feltDist y x
    · exact hcond x y hge (lt_of_lt_of_le hlt (add_le_add_right (min_le_left _ _) _))
    · push Not at hge
      have hmin : α - α / 2 < feltDist y x := by
        have : min ε (α / 2) ≤ α / 2 := min_le_right _ _
        linarith
      have hpos : 0 < feltDist y x := by linarith
      exact le_trans (feltDist_le_of_pasickiCond3 h3 hpos) hge.le

/-- Any self-map satisfying `PasickiCond2` is nonexpansive on pairs with `0 < feltDist y x`. -/
theorem feltDist_le_of_pasickiCond2 {f : X → X} (hf : PasickiCond2 f) {x y : X}
    (hpos : 0 < feltDist y x) :
    feltDist (f y) (f x) ≤ feltDist y x :=
  feltDist_le_of_pasickiCond3 (pasickiCond2_iff_pasickiCond3.mp hf) hpos

end ContractiveConditions

section OrbitConvergence

variable {X : Type*} [FeltMetricSpace X]

/-- If `f : X → X` satisfies `PasickiCond3` and its Picard orbit `x_n = f^[n] x₀` satisfies
`lim_{n → ∞} feltDist (x_{n+1}) (x_n) = 0`, then `(x_n)` is a $0$-Cauchy sequence. -/
theorem isZeroCauchySeq_iterate_of_pasickiCond3 {f : X → X} (hf : PasickiCond3 f) (x₀ : X)
    (hstep : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f^[n] x₀)) atTop (𝓝 0)) :
    IsZeroCauchySeq (fun n ↦ f^[n] x₀) := by
  classical
  rw [isZeroCauchySeq_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨η, hη, hnot'⟩ := hnot
  obtain ⟨ε, hε, hcond3⟩ := hf (η / 2) (half_pos hη)
  set ε' : ℝ := min ε (η / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hη)
  obtain ⟨δ, hδ, hunif⟩ := @feltDist_uniform_cont X _ (ε' / 16) (by positivity)
  rw [Metric.tendsto_atTop] at hstep
  obtain ⟨N₀, hN₀⟩ := hstep (min δ (η / 2)) (lt_min hδ (half_pos hη))
  have hstep_bound : ∀ k ≥ N₀,
      feltDist (f^[k + 1] x₀) (f^[k] x₀) < δ ∧ feltDist (f^[k + 1] x₀) (f^[k] x₀) < η / 2 := by
    intro k hk
    have h0 := hN₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (feltDist_nonneg _ _)] at h0
    exact ⟨lt_of_lt_of_le h0 (min_le_left _ _), lt_of_lt_of_le h0 (min_le_right _ _)⟩
  obtain ⟨m₀, hm₀, n₀, hn₀, hfar₀⟩ := hnot' N₀
  let n : ℕ := min n₀ m₀
  let m : ℕ := max n₀ m₀
  have hnN : N₀ ≤ n := le_min hn₀ hm₀
  have hnm : n ≤ m := min_le_max
  have hfar : η ≤ feltDist (f^[n] x₀) (f^[m] x₀) := by
    dsimp [n, m]
    rcases le_total n₀ m₀ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact hfar₀
    · rw [min_eq_right hle, max_eq_left hle, feltDist_comm]
      exact hfar₀
  have hself_small : ∀ k ≥ N₀, feltDist (f^[k] x₀) (f^[k] x₀) < η / 2 + ε' / 16 := by
    intro k hk
    obtain ⟨hkδ, hkη⟩ := hstep_bound k hk
    have hdiff := abs_lt.mp (hunif (f^[k] x₀) (f^[k] x₀) (f^[k + 1] x₀) hkδ)
    linarith
  let a : ℕ → ℝ := fun j ↦ feltDist (f^[n] x₀) (f^[n + j] x₀)
  have ha1 : a 1 < η / 2 := by
    dsimp [a]
    rw [feltDist_comm]
    exact (hstep_bound n hnN).2
  have haJ : η / 2 + ε' / 4 ≤ a (m - n) := by
    have hnm_add : n + (m - n) = m := Nat.add_sub_of_le hnm
    have h1 : a (m - n) = feltDist (f^[n] x₀) (f^[m] x₀) := by
      dsimp [a]
      rw [hnm_add]
    have h2 : ε' ≤ η / 2 := min_le_right _ _
    linarith
  have hastep : ∀ j : ℕ, |a (j + 1) - a j| < ε' / 16 := by
    intro j
    have hnj : N₀ ≤ n + j := le_trans hnN (Nat.le_add_right n j)
    have hδj : feltDist (f^[n + j + 1] x₀) (f^[n + j] x₀) < δ := (hstep_bound (n + j) hnj).1
    have hdiff := hunif (f^[n] x₀) (f^[n + j] x₀) (f^[n + j + 1] x₀) hδj
    dsimp [a]
    rw [← Nat.add_assoc, feltDist_comm (f^[n] x₀) (f^[n + j + 1] x₀),
      feltDist_comm (f^[n] x₀) (f^[n + j] x₀)]
    exact hdiff
  have hex : ∃ j : ℕ, η / 2 + ε' / 4 ≤ a j := ⟨m - n, haJ⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_ge : η / 2 + ε' / 4 ≤ a j₀ := Nat.find_spec hex
  have hj₀_ne0 : j₀ ≠ 0 := by
    intro h0
    have h0' : η / 2 + ε' / 4 ≤ a 0 := by simpa [h0] using hj₀_ge
    have ha0 : a 0 < η / 2 + ε' / 16 := by
      simpa [a] using hself_small n hnN
    linarith
  have hj₀_ne1 : j₀ ≠ 1 := by
    intro h1
    have h1' : η / 2 + ε' / 4 ≤ a 1 := by simpa [h1] using hj₀_ge
    linarith
  have hj₀_two : 2 ≤ j₀ := by omega
  have hprev_lt : a (j₀ - 1) < η / 2 + ε' / 4 := by
    have hnot_prev := Nat.find_min hex (m := j₀ - 1) (by omega)
    push Not at hnot_prev
    exact hnot_prev
  have hj₀_lt : a j₀ < η / 2 + ε' / 4 + ε' / 16 := by
    have hstep_prev := abs_lt.mp (hastep (j₀ - 1))
    have hsucc : (j₀ - 1) + 1 = j₀ := by omega
    rw [hsucc] at hstep_prev
    linarith
  let r : ℕ := n + j₀
  have hrN : N₀ ≤ r := le_trans hnN (Nat.le_add_right n j₀)
  have hband_low : η / 2 ≤ feltDist (f^[n] x₀) (f^[r] x₀) := by
    change η / 2 ≤ a j₀
    linarith
  have hband_high : feltDist (f^[n] x₀) (f^[r] x₀) < η / 2 + ε := by
    have hle : ε' ≤ ε := min_le_left _ _
    change a j₀ < η / 2 + ε
    linarith
  have hcontr_step : feltDist (f^[n + 1] x₀) (f^[r + 1] x₀) ≤ η / 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hcond3 (f^[r] x₀) (f^[n] x₀) hband_low hband_high
  have hdiff1 :
      |feltDist (f^[n + 1] x₀) (f^[r] x₀) - feltDist (f^[n] x₀) (f^[r] x₀)| < ε' / 16 :=
    hunif (f^[r] x₀) (f^[n] x₀) (f^[n + 1] x₀) (hstep_bound n hnN).1
  have hdiff2 :
      |feltDist (f^[r + 1] x₀) (f^[n + 1] x₀) - feltDist (f^[r] x₀) (f^[n + 1] x₀)| < ε' / 16 :=
    hunif (f^[n + 1] x₀) (f^[r] x₀) (f^[r + 1] x₀) (hstep_bound r hrN).1
  have habs1 := abs_lt.mp hdiff1
  have habs2 := abs_lt.mp hdiff2
  rw [feltDist_comm (f^[r + 1] x₀) (f^[n + 1] x₀),
    feltDist_comm (f^[r] x₀) (f^[n + 1] x₀)] at habs2
  have hnr_eq : a j₀ = feltDist (f^[n] x₀) (f^[r] x₀) := rfl
  linarith

/-- In a $0$-complete felt metric space, any Picard orbit `x_n = f^[n] x₀` satisfying
`PasickiCond3` and `lim_{n → ∞} feltDist (x_{n+1}) (x_n) = 0` converges at felt distance zero to
some point `x : X` with `feltDist x x = 0` (Pasicki, *Topology Appl.* 282 (2020), Theorem 6.6). -/
theorem exists_tendsto_feltDist_zero_of_pasickiCond3 [ZeroCompleteSpace X] {f : X → X}
    (hf : PasickiCond3 f) (x₀ : X)
    (hstep : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f^[n] x₀)) atTop (𝓝 0)) :
    ∃ x : X, Tendsto (fun n ↦ feltDist (f^[n] x₀) x) atTop (𝓝 0) ∧ feltDist x x = 0 := by
  obtain ⟨x, hx⟩ := ZeroCompleteSpace.zeroComplete (fun n ↦ f^[n] x₀)
    (isZeroCauchySeq_iterate_of_pasickiCond3 hf x₀ hstep)
  exact ⟨x, hx, feltDist_self_eq_zero_of_tendsto_zero hx⟩

/-- Equation `(4)`: if `feltDist (f^[n] x₀) x → 0`, then
`|feltDist (f^[n + 1] x₀) (f x) - feltDist x (f x)| → 0`. -/
theorem tendsto_abs_feltDist_iterate_sub_zero {f : X → X} {x₀ x : X}
    (hx : Tendsto (fun n ↦ feltDist (f^[n] x₀) x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |feltDist (f^[n + 1] x₀) (f x) - feltDist x (f x)|) atTop (𝓝 0) := by
  have hx_shift : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) x) atTop (𝓝 0) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f x)) atTop (𝓝 (feltDist x (f x))) :=
    tendsto_feltDist_right_of_tendsto_zero hx_shift (f x)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h0 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_abs]
  rw [Real.dist_eq] at h0
  exact h0

end OrbitConvergence

section MainTheorem

variable {X : Type*} [FeltMetricSpace X] [ZeroCompleteSpace X]

/-- **Pasicki's Fixed-Point Theorem** (`arXiv:2107.01022v3`, Theorem 2): if `(X, p)` is a
$0$-complete felt metric space, `f : X → X` satisfies `PasickiCond2 f` or `PasickiCond3 f`, and
`lim_{n → ∞} p (f^[n + 1] x₀) (f^[n] x₀) = 0`, then there exists `x : X` such that
`lim_{n → ∞} p (f^[n] x₀) x = p x x = 0` and `f x = x`. -/
theorem pasicki_fixed_point {f : X → X} (x₀ : X)
    (hstep : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f^[n] x₀)) atTop (𝓝 0))
    (hcond : PasickiCond2 f ∨ PasickiCond3 f) :
    ∃ x : X, Tendsto (fun n ↦ feltDist (f^[n] x₀) x) atTop (𝓝 0) ∧ feltDist x x = 0 ∧ f x = x := by
  have h3 : PasickiCond3 f := by
    rcases hcond with h2 | h3
    · exact pasickiCond2_iff_pasickiCond3.mp h2
    · exact h3
  obtain ⟨x, hx, hxx⟩ := exists_tendsto_feltDist_zero_of_pasickiCond3 h3 x₀ hstep
  refine ⟨x, hx, hxx, ?_⟩
  by_cases hev : ∃ n₀ : ℕ, ∀ n > n₀, feltDist (f^[n] x₀) x = 0
  · obtain ⟨n₀, hn₀⟩ := hev
    have h1 : f^[n₀ + 1] x₀ = x := eq_of_feltDist_eq_zero (hn₀ (n₀ + 1) (by omega))
    have h2 : f^[n₀ + 2] x₀ = x := eq_of_feltDist_eq_zero (hn₀ (n₀ + 2) (by omega))
    calc
      f x = f (f^[n₀ + 1] x₀) := by rw [h1]
      _ = f^[n₀ + 2] x₀ := by rw [← Function.iterate_succ_apply' f (n₀ + 1) x₀]
      _ = x := h2
  · push Not at hev
    apply eq_of_feltDist_eq_zero
    by_contra hne
    have hpos : 0 < feltDist x (f x) := by
      rw [feltDist_comm]
      exact lt_of_le_of_ne (feltDist_nonneg (f x) x) (Ne.symm hne)
    set β : ℝ := feltDist x (f x) / 2
    have hβ : 0 < β := half_pos hpos
    have hcon4 := tendsto_abs_feltDist_iterate_sub_zero (f := f) hx
    rw [Metric.tendsto_atTop] at hcon4 hx
    obtain ⟨N₁, hN₁⟩ := hcon4 β hβ
    obtain ⟨N₂, hN₂⟩ := hx β hβ
    obtain ⟨n, hn_gt, hn_pos⟩ := hev (max N₁ N₂)
    have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_of_lt hn_gt)
    have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_of_lt hn_gt)
    have hbig : β < feltDist (f^[n + 1] x₀) (f x) := by
      have h0 := hN₁ n hn1
      rw [Real.dist_eq, sub_zero, abs_abs] at h0
      have habs := abs_lt.mp h0
      dsimp [β] at habs ⊢
      linarith
    have hsmall : feltDist (f^[n] x₀) x < β := by
      have h0 := hN₂ n hn2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (feltDist_nonneg _ _)] at h0
      exact h0
    have hα : 0 < feltDist (f^[n] x₀) x :=
      lt_of_le_of_ne (feltDist_nonneg _ _) (Ne.symm hn_pos)
    have hle : feltDist (f^[n + 1] x₀) (f x) ≤ feltDist (f^[n] x₀) x := by
      rw [Function.iterate_succ_apply']
      exact feltDist_le_of_pasickiCond3 h3 hα
    linarith

/-- Specialization of `pasicki_fixed_point` to `PasickiCond2`. -/
theorem pasicki_fixed_point_of_cond2 {f : X → X} (x₀ : X)
    (hstep : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f^[n] x₀)) atTop (𝓝 0))
    (h2 : PasickiCond2 f) :
    ∃ x : X, Tendsto (fun n ↦ feltDist (f^[n] x₀) x) atTop (𝓝 0) ∧ feltDist x x = 0 ∧ f x = x :=
  pasicki_fixed_point x₀ hstep (Or.inl h2)

/-- Specialization of `pasicki_fixed_point` to `PasickiCond3`. -/
theorem pasicki_fixed_point_of_cond3 {f : X → X} (x₀ : X)
    (hstep : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f^[n] x₀)) atTop (𝓝 0))
    (h3 : PasickiCond3 f) :
    ∃ x : X, Tendsto (fun n ↦ feltDist (f^[n] x₀) x) atTop (𝓝 0) ∧ feltDist x x = 0 ∧ f x = x :=
  pasicki_fixed_point x₀ hstep (Or.inr h3)

end MainTheorem

section BanachSpecialization

variable {X : Type*} [FeltMetricSpace X]

/-- Any `c`-contraction (`0 ≤ c < 1`) on a felt metric space satisfies `PasickiCond3`. -/
theorem pasickiCond3_of_contraction {f : X → X} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ x y : X, feltDist (f y) (f x) ≤ c * feltDist y x) :
    PasickiCond3 f := by
  intro α hα
  have hc1' : 0 < 1 - c := sub_pos.mpr hc1
  have hcpos : 0 < c + 1 := by linarith
  refine ⟨(1 - c) * α / (c + 1), div_pos (mul_pos hc1' hα) hcpos, fun x y _ hlt ↦ ?_⟩
  have h1 : feltDist (f y) (f x) ≤ c * feltDist y x := hcontr x y
  have h2 : c * feltDist y x ≤ c * (α + (1 - c) * α / (c + 1)) :=
    mul_le_mul_of_nonneg_left hlt.le hc0
  have h3 : c * (α + (1 - c) * α / (c + 1)) ≤ α := by
    rw [← sub_nonneg]
    have heq : α - c * (α + (1 - c) * α / (c + 1)) = (1 - c) * α / (c + 1) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg hc1'.le hα.le) hcpos.le
  exact le_trans h1 (le_trans h2 h3)

/-- Helper bound: iterates of a `c`-contraction satisfy
`feltDist (f^[n + 1] x₀) (f^[n] x₀) ≤ c ^ n * feltDist (f x₀) x₀`. -/
private lemma feltDist_iterate_step_le_pow {f : X → X} {c : ℝ} (hc0 : 0 ≤ c)
    (hcontr : ∀ x y : X, feltDist (f y) (f x) ≤ c * feltDist y x) (x₀ : X) (n : ℕ) :
    feltDist (f^[n + 1] x₀) (f^[n] x₀) ≤ c ^ n * feltDist (f x₀) x₀ := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      feltDist (f^[k + 2] x₀) (f^[k + 1] x₀)
          = feltDist (f (f^[k + 1] x₀)) (f (f^[k] x₀)) := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      _ ≤ c * feltDist (f^[k + 1] x₀) (f^[k] x₀) := hcontr (f^[k] x₀) (f^[k + 1] x₀)
      _ ≤ c * (c ^ k * feltDist (f x₀) x₀) := mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (k + 1) * feltDist (f x₀) x₀ := by ring

/-- **Banach Fixed-Point Theorem on $0$-complete felt metric spaces** (`arXiv:2107.01022v3`,
concluding remark): if `(X, p)` is $0$-complete and `p(fy, fx) ≤ c p(y, x)` with `0 ≤ c < 1`,
then for every `x₀ : X` there exists `x : X` with `lim_{n → ∞} p(f^[n] x₀, x) = p(x, x) = 0` and
`f x = x`. -/
theorem banach_fixed_point_feltMetric_iterate [ZeroCompleteSpace X] {f : X → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ x y : X, feltDist (f y) (f x) ≤ c * feltDist y x) (x₀ : X) :
    ∃ x : X, Tendsto (fun n ↦ feltDist (f^[n] x₀) x) atTop (𝓝 0) ∧ feltDist x x = 0 ∧ f x = x := by
  have hstep : Tendsto (fun n ↦ feltDist (f^[n + 1] x₀) (f^[n] x₀)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ c ^ n * feltDist (f x₀) x₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (feltDist (f x₀) x₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ feltDist_nonneg _ _) (feltDist_iterate_step_le_pow hc0 hcontr x₀)
  exact pasicki_fixed_point_of_cond3 x₀ hstep (pasickiCond3_of_contraction hc0 hc1 hcontr)

/-- Uniqueness and existence of the fixed point for a Banach contraction on a $0$-complete felt
metric space. -/
theorem banach_fixed_point_feltMetric [ZeroCompleteSpace X] {f : X → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ x y : X, feltDist (f y) (f x) ≤ c * feltDist y x) (x₀ : X) :
    ∃! x : X, f x = x := by
  obtain ⟨x, _, _, hfx⟩ := banach_fixed_point_feltMetric_iterate hc0 hc1 hcontr x₀
  refine ⟨x, hfx, fun y hfy ↦ ?_⟩
  apply eq_of_feltDist_eq_zero
  have hle : feltDist y x ≤ c * feltDist y x := by
    calc
      feltDist y x = feltDist (f y) (f x) := by rw [hfy, hfx]
      _ ≤ c * feltDist y x := hcontr x y
  have hnonneg : 0 ≤ feltDist y x := feltDist_nonneg y x
  nlinarith

end BanachSpecialization

section ConcreteWitnesses

/-- A nonlinear piecewise-rational map on `ℝ` that satisfies `PasickiCond3` without being a global
Banach contraction for any `c < 1`. -/
noncomputable def nonBanachContractionReal (x : ℝ) : ℝ :=
  if 0 ≤ x then x / (1 + x) else 0

private lemma abs_nonBanachContractionReal_sub_le (x y : ℝ) :
    |nonBanachContractionReal y - nonBanachContractionReal x| ≤ |y - x| / (1 + |y - x|) := by
  unfold nonBanachContractionReal
  split_ifs with hy hx hx
  · have h1y : 0 < 1 + y := by linarith
    have h1x : 0 < 1 + x := by linarith
    have h1yx : 0 < 1 + |y - x| := by positivity
    have hdiff : y / (1 + y) - x / (1 + x) = (y - x) / ((1 + y) * (1 + x)) := by
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos h1y h1x)]
    rw [div_le_div_iff₀ (mul_pos h1y h1x) h1yx]
    have hprod : 1 + |y - x| ≤ (1 + y) * (1 + x) := by
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        nlinarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
        nlinarith
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  · have h1y : 0 < 1 + y := by linarith
    have h1yx : 0 < 1 + |y - x| := by positivity
    rw [sub_zero, abs_of_nonneg (div_nonneg hy h1y.le)]
    rw [div_le_div_iff₀ h1y h1yx]
    have hy_le : y ≤ |y - x| := by
      have : 0 ≤ y - x := by linarith
      rw [abs_of_nonneg this]
      linarith
    nlinarith
  · have h1x : 0 < 1 + x := by linarith
    have h1yx : 0 < 1 + |y - x| := by positivity
    rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg hx h1x.le)]
    rw [div_le_div_iff₀ h1x h1yx]
    have hx_le : x ≤ |y - x| := by
      have : y - x ≤ 0 := by linarith
      rw [abs_of_nonpos this]
      linarith
    nlinarith
  · simp only [sub_self, abs_zero]
    positivity

/-- `nonBanachContractionReal` satisfies `PasickiCond3` on `(ℝ, feltMetricSpaceOfMetricSpace ℝ)`. -/
theorem pasickiCond3_nonBanachContractionReal :
    @PasickiCond3 ℝ (feltMetricSpaceOfMetricSpace ℝ) nonBanachContractionReal := by
  let inst : FeltMetricSpace ℝ := feltMetricSpaceOfMetricSpace ℝ
  intro α hα
  refine ⟨α ^ 2, sq_pos_of_pos hα, fun x y _ hlt ↦ ?_⟩
  change |nonBanachContractionReal y - nonBanachContractionReal x| ≤ α
  have h1 : |nonBanachContractionReal y - nonBanachContractionReal x| ≤
      |y - x| / (1 + |y - x|) :=
    abs_nonBanachContractionReal_sub_le x y
  have h2 : |y - x| / (1 + |y - x|) ≤ (α + α ^ 2) / (1 + (α + α ^ 2)) := by
    have hd1 : 0 < 1 + |y - x| := by positivity
    have hd2 : 0 < 1 + (α + α ^ 2) := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hle : |y - x| ≤ α + α ^ 2 := hlt.le
    nlinarith
  have h3 : (α + α ^ 2) / (1 + (α + α ^ 2)) ≤ α := by
    have hd2 : 0 < 1 + (α + α ^ 2) := by positivity
    rw [div_le_iff₀ hd2]
    have hcube : 0 ≤ α ^ 3 := pow_nonneg hα.le 3
    nlinarith
  exact le_trans h1 (le_trans h2 h3)

/-- `nonBanachContractionReal` is not a global `c`-contraction on `ℝ` for any `c < 1`. -/
theorem not_contraction_nonBanachContractionReal :
    ¬ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x y : ℝ, |nonBanachContractionReal y - nonBanachContractionReal x| ≤ c * |y - x| := by
  rintro ⟨c, hc0, hc1, hcontr⟩
  have hpos : 0 < 1 - c := sub_pos.mpr hc1
  set t : ℝ := (1 - c) / (2 * c + 1)
  have ht : 0 < t := div_pos hpos (by linarith)
  have hspec := hcontr 0 t
  have hft : nonBanachContractionReal t = t / (1 + t) := by
    simp [nonBanachContractionReal, ht.le]
  have hf0 : nonBanachContractionReal 0 = 0 := by
    simp [nonBanachContractionReal]
  rw [hft, hf0, sub_zero, sub_zero, abs_of_pos ht,
    abs_of_pos (div_pos ht (by linarith))] at hspec
  rw [div_le_iff₀ (by linarith)] at hspec
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · linarith
  · have h1t : 1 + t < 1 / max c (1 / 2) := by
      have hcmax : 0 < max c (1 / 2) := lt_of_lt_of_le hc_pos (le_max_left _ _)
      rw [lt_div_iff₀ hcmax]
      dsimp [t]
      rcases le_total c (1 / 2) with hle | hle
      · rw [max_eq_right hle]
        have heq : (1 + (1 - c) / (2 * c + 1)) * (1 / 2) = (c + 2) / (4 * c + 2) := by
          field_simp
          ring
        rw [heq, div_lt_one (by linarith)]
        linarith
      · rw [max_eq_left hle]
        have heq : (1 + (1 - c) / (2 * c + 1)) * c = (c ^ 2 + 2 * c) / (2 * c + 1) := by
          field_simp
          ring
        rw [heq, div_lt_one (by linarith)]
        nlinarith
    have hct : c * (1 + t) < 1 := by
      have hle_max : c ≤ max c (1 / 2) := le_max_left _ _
      have hcmax : 0 < max c (1 / 2) := lt_of_lt_of_le hc_pos hle_max
      calc
        c * (1 + t) ≤ max c (1 / 2) * (1 + t) :=
          mul_le_mul_of_nonneg_right hle_max (by linarith)
        _ < max c (1 / 2) * (1 / max c (1 / 2)) :=
          mul_lt_mul_of_pos_left h1t hcmax
        _ = 1 := mul_one_div_cancel hcmax.ne'
    have hlt : c * t * (1 + t) < t := by
      have hmul := mul_lt_mul_of_pos_left hct ht
      linarith
    linarith

/-- Non-metric witness: `x ↦ x / 2` on the non-metric $0$-complete felt metric space
`(ℝ, shiftedAbsFeltMetricSpace)` satisfies all hypotheses of `pasicki_fixed_point` and converges
to `0` with `feltDist 0 0 = 0`. -/
theorem halfShiftedReal_fixed_point (x₀ : ℝ) :
    @PasickiCond3 ℝ shiftedAbsFeltMetricSpace (fun x ↦ x / 2) ∧
      ∃ x : ℝ,
        Tendsto (fun n ↦ @feltDist ℝ shiftedAbsFeltMetricSpace ((fun x ↦ x / 2)^[n] x₀) x)
          atTop (𝓝 0) ∧
        @feltDist ℝ shiftedAbsFeltMetricSpace x x = 0 ∧
        x / 2 = x := by
  let instF : FeltMetricSpace ℝ := shiftedAbsFeltMetricSpace
  have hzc : ZeroCompleteSpace ℝ := zeroCompleteSpace_shiftedAbsFeltMetricSpace
  have hcontr : ∀ x y : ℝ, feltDist (y / 2) (x / 2) ≤ (1 / 2 : ℝ) * feltDist y x := by
    intro x y
    change |y / 2 - x / 2| + |y / 2| + |x / 2| ≤ (1 / 2 : ℝ) * (|y - x| + |y| + |x|)
    have h1 : |y / 2 - x / 2| = (1 / 2 : ℝ) * |y - x| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have h2 : |y / 2| = (1 / 2 : ℝ) * |y| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have h3 : |x / 2| = (1 / 2 : ℝ) * |x| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith
  exact ⟨pasickiCond3_of_contraction (by norm_num) (by norm_num) hcontr,
    banach_fixed_point_feltMetric_iterate (by norm_num) (by norm_num) hcontr x₀⟩

end ConcreteWitnesses

end Papers.arxiv_2107_01022
