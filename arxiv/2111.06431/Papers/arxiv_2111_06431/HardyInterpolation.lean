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

public import Papers.arxiv_2111_06431.StepanovHardy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Power-Weighted Hardy and Interval `H²` Interpolation Inequalities

Formalization of Lemmas 3.2, 3.3, and 3.4 from Section 3
of Fathi Hassine, *Stabilization for Euler-Bernoulli beam equation with a local
degenerated Kelvin-Voigt damping* (`arXiv:2111.06431v1`,
`Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».weighted_hardy_power_Ioo` (`Lemma 3.2`)
  and `Papers.«arxiv-2111.06431».weighted_hardy_critical_Ioo` (`Lemma 3.3`):
  power-weighted Hardy inequalities on `(0, 1)`, including `α = 1`.
* `Papers.«arxiv-2111.06431».h2_unit_interval_deriv_norm_le`,
  `Papers.«arxiv-2111.06431».h2_interval_deriv_norm_le`, and
  `Papers.«arxiv-2111.06431».h2_interval_deriv_norm_missing_parens_counterexample`
  (`Lemma 3.4`): unit-interval and domain-scaled `H²(c, d; ℂ)` interpolation
  inequalities (`K = 9`) and counterexample to the literal parenthesization in the source.

## Formalization notes

* The displayed interpolation bound omits outer parentheses around `(d - c) ‖f''‖ + (d - c)⁻¹ ‖f‖`
  (disproved by `h2_interval_deriv_norm_missing_parens_counterexample`);
  `h2_interval_deriv_norm_le` formalizes the valid two-term inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

/-! ### Power-weighted Hardy inequalities on `(0, 1)` -/

section PowerHardy

private lemma intervalIntegral_eq_setIntegral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma integrableOn_Ioc_of_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) : IntegrableOn f (Ioc a b) volume :=
  (integrableOn_Ioc_iff_integrableOn_Ioo).2 hf

private lemma intervalIntegrable_of_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Ioo a b) volume) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf

private lemma setIntegral_Ioo_mono_set {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (hac : a ≤ c) (hdb : d ≤ b) :
    ∫ x in Ioo c d, f x ≤ ∫ x in Ioo a b, f x :=
  setIntegral_mono_set hf ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hnonneg))
    (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo hac hdb hx)

private lemma aeStronglyMeasurable_deriv_of_local_h1 {y : ℝ → ℂ}
    (hy_h1 : ∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) :
    AEStronglyMeasurable (deriv y) (volume.restrict (Ioo 0 1)) := by
  let I : ℕ → Set ℝ := fun n ↦ Ioo (1 / (n + 2 : ℝ)) 1
  have hU : (⋃ n : ℕ, I n) = Ioo 0 1 := by
    ext x; simp only [mem_iUnion, mem_Ioo, I]
    refine ⟨fun ⟨_, hn1, hn2⟩ ↦ ⟨lt_trans (by positivity) hn1, hn2⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
    refine ⟨n, ?_, hx1⟩
    rw [one_div, inv_lt_comm₀ (by positivity) hx0]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← hU, aestronglyMeasurable_iUnion_iff]
  intro n
  exact (hy_h1 (1 / (n + 2 : ℝ))
    ⟨by positivity, (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
      (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩).memLp_deriv.aestronglyMeasurable

private lemma aeStronglyMeasurable_rpow_Ioo {a b : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ x ^ p) (volume.restrict (Ioo a b)) :=
  (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id)
    (fun x (hx : x ∈ Ioo a b) ↦ Or.inl (lt_of_le_of_lt ha hx.1).ne')).aestronglyMeasurable
    measurableSet_Ioo

/-- Power-weighted Hardy inequality on `(0, 1)`:
if `1 < α ∧ α - 2 ≤ β` or `0 ≤ α ∧ α < 1 ∧ -1 < β`, there exists `C > 0` independent of `y` such
that for every function `y : ℝ → ℂ` locally `H¹` on `(0, 1]` with `y 1 = 0` and
`x ^ α * ‖deriv y x‖ ^ 2 ∈ L¹(0, 1)`, `x ^ β * ‖y x‖ ^ 2` is integrable on `(0, 1)` and satisfies
`∫ x in Ioo (0:ℝ) 1, x ^ β * ‖y x‖ ^ 2 ≤ C * ∫ x in Ioo (0:ℝ) 1, x ^ α * ‖deriv y x‖ ^ 2`. -/
theorem weighted_hardy_power_Ioo {α β : ℝ}
    (hαβ : (1 < α ∧ α - 2 ≤ β) ∨ (0 ≤ α ∧ α < 1 ∧ -1 < β)) :
    ∃ C > 0, ∀ y : ℝ → ℂ,
      ContinuousOn y (Ioc 0 1) →
      (∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) →
      y 1 = 0 →
      IntegrableOn (fun x ↦ x ^ α * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume →
      IntegrableOn (fun x ↦ x ^ β * ‖y x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖y x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖deriv y x‖ ^ 2 := by
  have hβ_gt : -1 < β := by rcases hαβ with ⟨hα1, hβα⟩ | ⟨_, _, hβ1⟩ <;> linarith
  have hβ_pos : 0 < β + 1 := by linarith
  have hα_ne1 : -α ≠ -1 := by rcases hαβ with ⟨hα1, _⟩ | ⟨_, hα1, _⟩ <;> linarith
  have h0_notMem : ∀ a ∈ Ioo (0 : ℝ) 1, (0 : ℝ) ∉ uIcc a 1 := fun a ha hmem ↦ by
    rw [uIcc_of_le ha.2.le] at hmem; linarith [hmem.1, ha.1]
  have h_rpow_β_int : ∀ a ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun t : ℝ ↦ t ^ β) (Ioo 0 a) volume :=
    fun a ha ↦ by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.le]
      exact intervalIntegral.intervalIntegrable_rpow' hβ_gt
  have h_rpow_α_int : ∀ a ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun s : ℝ ↦ (s ^ α)⁻¹) (Ioo a 1) volume := fun a ha ↦ by
    refine IntegrableOn.congr_fun ?_
      (fun s hs ↦ Real.rpow_neg (ha.1.trans hs.1).le α) measurableSet_Ioo
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
    exact intervalIntegral.intervalIntegrable_rpow (Or.inr (h0_notMem a ha))
  have h_int_inv_α : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∫ s in a..1, (s ^ α)⁻¹ = (1 - a ^ (1 - α)) / (1 - α) := fun a ha ↦ by
    have hcongr : ∫ s in a..1, (s ^ α)⁻¹ = ∫ s in a..1, s ^ (-α) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ha.2.le] at hs; exact (Real.rpow_neg (ha.1.trans hs.1).le α).symm)
    rw [hcongr, integral_rpow (Or.inr ⟨hα_ne1, h0_notMem a ha⟩),
      Real.one_rpow, show -α + 1 = 1 - α by ring]
  have hK_exists : ∃ K > 0, ∀ a ∈ Ioo (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..a, t ^ β) * (∫ s in a..1, (s ^ α)⁻¹) ≤ K := by
    rcases hαβ with ⟨hα1, hβα⟩ | ⟨hα0, hα1, hβ1⟩
    · have hα_sub : 0 < α - 1 := by linarith
      have hβα_nonneg : 0 ≤ β - α + 2 := by linarith
      refine ⟨((β + 1) * (α - 1))⁻¹, by positivity, fun a ha ↦ ?_⟩
      have h1 : ∫ t in (0 : ℝ)..a, t ^ β = a ^ (β + 1) / (β + 1) := by
        rw [integral_rpow (Or.inl hβ_gt), Real.zero_rpow hβ_pos.ne', sub_zero]
      have h2 : ∫ s in a..1, (s ^ α)⁻¹ ≤ a ^ (1 - α) / (α - 1) := by
        rw [h_int_inv_α a ha, show (1 - a ^ (1 - α)) / (1 - α) = (a ^ (1 - α) - 1) / (α - 1) by
          have h1a : 1 - α ≠ 0 := by linarith
          field_simp [hα_sub.ne', h1a]; ring]
        gcongr; linarith
      rw [h1]
      calc (a ^ (β + 1) / (β + 1)) * (∫ s in a..1, (s ^ α)⁻¹)
          ≤ (a ^ (β + 1) / (β + 1)) * (a ^ (1 - α) / (α - 1)) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg (Real.rpow_nonneg ha.1.le _) hβ_pos.le)
        _ = a ^ (β - α + 2) * ((β + 1) * (α - 1))⁻¹ := by
            have hpow : a ^ (β + 1) * a ^ (1 - α) = a ^ (β - α + 2) := by
              rw [← Real.rpow_add ha.1]; ring_nf
            rw [div_mul_div_comm, hpow, div_eq_mul_inv]
        _ ≤ 1 * ((β + 1) * (α - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_one ha.1.le ha.2.le hβα_nonneg) (by positivity)
        _ = ((β + 1) * (α - 1))⁻¹ := one_mul _
    · have h1_α : 0 < 1 - α := by linarith
      refine ⟨((β + 1) * (1 - α))⁻¹, by positivity, fun a ha ↦ ?_⟩
      have h1 : ∫ t in (0 : ℝ)..a, t ^ β ≤ (β + 1)⁻¹ := by
        rw [integral_rpow (Or.inl hβ_gt), Real.zero_rpow hβ_pos.ne', sub_zero, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one ha.1.le ha.2.le hβ_pos.le)
      have h2 : ∫ s in a..1, (s ^ α)⁻¹ ≤ (1 - α)⁻¹ := by
        rw [h_int_inv_α a ha, div_eq_mul_inv]
        have : 0 ≤ a ^ (1 - α) := Real.rpow_nonneg ha.1.le _
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      calc (∫ t in (0 : ℝ)..a, t ^ β) * (∫ s in a..1, (s ^ α)⁻¹)
          ≤ (β + 1)⁻¹ * (1 - α)⁻¹ :=
            mul_le_mul h1 h2 (intervalIntegral.integral_nonneg ha.2.le fun s hs ↦
              inv_nonneg.2 (Real.rpow_nonneg (ha.1.trans_le hs.1).le _)) (by positivity)
        _ = ((β + 1) * (1 - α))⁻¹ := (mul_inv _ _).symm
  obtain ⟨K, hK_pos, hK⟩ := hK_exists
  refine ⟨4 * K, by positivity, fun y _ hy_h1 hy1 hy_int ↦ ?_⟩
  have hstep := stepanov_hardy_sufficient_dual (L := 1) (K := K)
    (ρ₁ := fun x ↦ x ^ β) (ρ₂ := fun x ↦ x ^ α) zero_lt_one
    (aeStronglyMeasurable_rpow_Ioo le_rfl β) (aeStronglyMeasurable_rpow_Ioo le_rfl α)
    (fun x hx ↦ Real.rpow_pos_of_pos hx.1 _) (fun x hx ↦ Real.rpow_pos_of_pos hx.1 _)
    h_rpow_β_int h_rpow_α_int hK_pos.le hK
    (aeStronglyMeasurable_deriv_of_local_h1 hy_h1) hy_int
  have hftc : ∀ x ∈ Ioo (0 : ℝ) 1, ‖∫ s in x..1, deriv y s‖ ^ 2 = ‖y x‖ ^ 2 := fun x hx ↦ by
    have heq :=
      (hy_h1 (x / 2) ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩).integral_deriv_eq_sub
        ⟨by linarith [hx.1], hx.2.le⟩ (right_mem_Icc.2 (by linarith [hx.1, hx.2]))
    rw [heq, hy1, zero_sub, norm_neg]
  have hcongr : EqOn (fun x ↦ x ^ β * ‖∫ s in x..1, deriv y s‖ ^ 2)
      (fun x ↦ x ^ β * ‖y x‖ ^ 2) (Ioo 0 1) := fun x hx ↦ by
    dsimp only; rw [hftc x hx]
  refine ⟨hstep.1.congr_fun hcongr measurableSet_Ioo, ?_⟩
  have h2 := hstep.2
  rw [intervalIntegral_eq_setIntegral_Ioo zero_le_one,
    intervalIntegral_eq_setIntegral_Ioo zero_le_one,
    setIntegral_congr_fun measurableSet_Ioo hcongr] at h2
  exact h2

/-- Critical power-weighted Hardy inequality on `(0, 1)`: for `0 ≤ α ≤ 2` (including the
critical case `α = 1`), there exists `C > 0` independent of `y` such that for every
`y : ℝ → ℂ` locally `H¹` on `(0, 1]` with `y 1 = 0` and `x ^ α * ‖deriv y x‖ ^ 2 ∈ L¹(0, 1)`,
`y ∈ L²(0, 1)` and
`∫ x in Ioo (0:ℝ) 1, ‖y x‖ ^ 2 ≤ C * ∫ x in Ioo (0:ℝ) 1, x ^ α * ‖deriv y x‖ ^ 2`. -/
theorem weighted_hardy_critical_Ioo {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    ∃ C > 0, ∀ y : ℝ → ℂ,
      ContinuousOn y (Ioc 0 1) →
      (∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) →
      y 1 = 0 →
      IntegrableOn (fun x ↦ x ^ α * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume →
      IntegrableOn (fun x ↦ ‖y x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖deriv y x‖ ^ 2 := by
  by_cases hα1 : α < 1
  · obtain ⟨C, hCpos, hC⟩ := weighted_hardy_power_Ioo (Or.inr ⟨hα0, hα1, neg_one_lt_zero⟩)
    exact ⟨C, hCpos, fun y hc hh h1 hi ↦ by
      simpa only [Real.rpow_zero, one_mul] using hC y hc hh h1 hi⟩
  · obtain ⟨C, hCpos, hC⟩ :=
      weighted_hardy_power_Ioo (α := 2) (β := 0) (Or.inl ⟨by norm_num, by norm_num⟩)
    refine ⟨C, hCpos, fun y hy_cont hy_h1 hy1 hy_int ↦ ?_⟩
    have hpt_le : ∀ x ∈ Ioo (0 : ℝ) 1,
        x ^ (2 : ℝ) * ‖deriv y x‖ ^ 2 ≤ x ^ α * ‖deriv y x‖ ^ 2 := fun x hx ↦
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hα2) (sq_nonneg _)
    have hy_int2 : IntegrableOn (fun x ↦ x ^ (2 : ℝ) * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume := by
      refine hy_int.mono' ((aeStronglyMeasurable_rpow_Ioo le_rfl 2).mul
        ((aeStronglyMeasurable_deriv_of_local_h1 hy_h1).norm.pow 2)) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))]
      exact hpt_le x hx
    obtain ⟨hL2, hle⟩ := hC y hy_cont hy_h1 hy1 hy_int2
    simp only [Real.rpow_zero, one_mul] at hL2 hle
    exact ⟨hL2, hle.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hy_int2 hy_int measurableSet_Ioo hpt_le) hCpos.le)⟩

end PowerHardy

/-! ### Interval `H²` interpolation inequality -/

section Interpolation

private lemma intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℂ} (hh : TauCeti.IsInL2Interval a b h) :
    ∫ t in a..b, ‖h t‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, ‖h t‖ ^ 2) := by
  have hp : ENNReal.ofReal 2 = 2 := by norm_num
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioo a b)) := by
    rw [hp]; exact memLp_const (1 : ℝ)
  have hh2 : MemLp (fun t ↦ ‖h t‖) (ENNReal.ofReal 2) (volume.restrict (Ioo a b)) := by
    rw [hp]; exact (TauCeti.isInL2Interval_iff.1 hh).norm
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 hh2
  have h1_int : ∫ _ : ℝ in Ioo a b, (1 : ℝ) = b - a := by simp [Real.volume_real_Ioo_of_le hab]
  simp only [one_mul, norm_norm, norm_one, one_pow, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rwa [h1_int, ← intervalIntegral_eq_setIntegral_Ioo hab,
    ← intervalIntegral_eq_setIntegral_Ioo hab] at hcs

/-- **Unit-interval `H²(0, 1; ℂ)` interpolation inequality**: for every `g ∈ H²(0, 1; ℂ)`,
`√(∫ x in (0:ℝ)..1, ‖deriv g x‖ ^ 2)` is bounded by
`9 * (√(∫ x in (0:ℝ)..1, ‖deriv (deriv g) x‖ ^ 2) + √(∫ x in (0:ℝ)..1, ‖g x‖ ^ 2))`. -/
theorem h2_unit_interval_deriv_norm_le {g : ℝ → ℂ} (hg : IsInH2Interval 0 1 g) :
    Real.sqrt (∫ x in (0 : ℝ)..1, ‖deriv g x‖ ^ 2) ≤
      9 * (Real.sqrt (∫ x in (0 : ℝ)..1, ‖deriv (deriv g) x‖ ^ 2) +
        Real.sqrt (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2)) := by
  have hg_int : IntervalIntegrable (deriv g) volume 0 1 := hg.1.intervalIntegrable_deriv zero_le_one
  have hg_norm_int : IntervalIntegrable (fun t ↦ ‖g t‖) volume 0 1 :=
    (hg.1.isInL2Interval.intervalIntegrable zero_le_one).norm
  have hnonneg_g'' : 0 ≤ ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv g x‖ ≤
      9 * (∫ t in (0 : ℝ)..1, ‖g t‖) + 9 * (∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖) := by
    intro x hx
    have hstep1 : ∀ ξ ∈ Ioo (0 : ℝ) (1 / 3), ∀ η ∈ Ioo (2 / 3 : ℝ) 1,
        ‖deriv g x‖ ≤ 3 * ‖g ξ‖ + 3 * ‖g η‖ + 3 * ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ := by
      intro ξ hξ η hη
      have hξη : ξ < η := by linarith [hξ.2, hη.1]
      have hξ_icc : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, by linarith [hξ.2]⟩
      have hη_icc : η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hη.1], hη.2.le⟩
      have hsub_ξη : uIcc ξ η ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hξη.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hξ_icc.1 hη_icc.2
      have hid : ((η - ξ : ℝ) : ℂ) * deriv g x =
          (g η - g ξ) + ∫ s in ξ..η, (deriv g x - deriv g s) := by
        have hconst : ((η - ξ : ℝ) : ℂ) * deriv g x = ∫ _ in ξ..η, deriv g x := by
          simp [Complex.real_smul]
        rw [hconst, (hg.1.integral_deriv_eq_sub hξ_icc hη_icc).symm,
          intervalIntegral.integral_sub intervalIntegrable_const (hg_int.mono_set hsub_ξη),
          add_sub_cancel]
      have hdiff_bound : ∀ s ∈ uIoc ξ η, ‖deriv g x - deriv g s‖ ≤
          ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ := fun s hs ↦ by
        rw [uIoc_of_le hξη.le] at hs
        have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hξ_icc.1.trans hs.1.le, hs.2.trans hη_icc.2⟩
        rw [← hg.2.integral_deriv_eq_sub hs_icc hx]
        calc ‖∫ u in s..x, deriv (deriv g) u‖
            ≤ ∫ u in uIoc s x, ‖deriv (deriv g) u‖ :=
              intervalIntegral.norm_integral_le_integral_norm_uIoc
          _ ≤ ∫ u in Ioc 0 1, ‖deriv (deriv g) u‖ :=
              setIntegral_mono_set (integrableOn_Ioc_of_Ioo
                (hg.2.memLp_deriv.integrable one_le_two).norm)
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ hu ↦
                  Ioc_subset_Ioc (le_min hs_icc.1 hx.1) (max_le hs_icc.2 hx.2) hu)
          _ = ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ :=
              (intervalIntegral.integral_of_le zero_le_one).symm
      have hnorm_id : (η - ξ) * ‖deriv g x‖ ≤
          ‖g η‖ + ‖g ξ‖ + (η - ξ) * ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ := by
        calc (η - ξ) * ‖deriv g x‖
            = ‖((η - ξ : ℝ) : ℂ) * deriv g x‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hξη)]
          _ ≤ (‖g η‖ + ‖g ξ‖) + (∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖) * |η - ξ| := by
                rw [hid]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
                  (intervalIntegral.norm_integral_le_of_norm_le_const hdiff_bound))
          _ = ‖g η‖ + ‖g ξ‖ + (η - ξ) * ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ := by
                rw [abs_of_pos (sub_pos.2 hξη)]; ring
      have h13 : (1 / 3 : ℝ) ≤ η - ξ := by linarith [hξ.2, hη.1]
      have hηξ_le1 : η - ξ ≤ 1 := by linarith [hξ.1, hη.2]
      nlinarith [norm_nonneg (deriv g x)]
    have hsub13 : uIcc (0 : ℝ) (1 / 3) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by norm_num)
    have hsub23 : uIcc (2 / 3 : ℝ) 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (by norm_num)
    have hstep2 : ∀ η ∈ Ioo (2 / 3 : ℝ) 1, (1 / 3 : ℝ) * ‖deriv g x‖ ≤
        ‖g η‖ + (3 * (∫ ξ in (0 : ℝ)..(1 / 3), ‖g ξ‖) +
          ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖) := by
      intro η hη
      have hint_g13 : IntervalIntegrable (fun ξ ↦ 3 * ‖g ξ‖) volume 0 (1 / 3) :=
        (hg_norm_int.mono_set hsub13).const_mul 3
      have hle1 : ∀ ξ ∈ Ioo (0 : ℝ) (1 / 3),
          ‖deriv g x‖ ≤ 3 * ‖g ξ‖ + (3 * ‖g η‖ + 3 * ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖) :=
        fun ξ hξ ↦ by linarith [hstep1 ξ hξ η hη]
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 3)
        intervalIntegrable_const (hint_g13.add intervalIntegrable_const) hle1
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_add hint_g13 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero] at hmono
      linarith
    have hint_g23 : IntervalIntegrable (fun η ↦ ‖g η‖) volume (2 / 3) 1 :=
      hg_norm_int.mono_set hsub23
    have hmono2 := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (2 / 3 : ℝ) ≤ 1)
      intervalIntegrable_const (hint_g23.add intervalIntegrable_const) hstep2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hint_g23 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono2
    norm_num at hmono2
    have hsum_g : (∫ t in (0 : ℝ)..(1 / 3), ‖g t‖) + (∫ t in (2 / 3 : ℝ)..1, ‖g t‖) ≤
        ∫ t in (0 : ℝ)..1, ‖g t‖ := by
      have h1 : ∫ t in (0 : ℝ)..(1 / 3), ‖g t‖ ≤ ∫ t in (0 : ℝ)..(2 / 3), ‖g t‖ := by
        rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num),
          intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
        exact setIntegral_Ioo_mono_set
          (hg.1.isInL2Interval.integrableOn.mono_set (Ioo_subset_Ioo_right (by norm_num))).norm
          (fun _ _ ↦ norm_nonneg _) le_rfl (by norm_num)
      have hsub023 : uIcc (0 : ℝ) (2 / 3) ⊆ uIcc 0 1 := by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (by norm_num)
      have hadj := integral_add_adjacent_intervals (a := 0) (b := 2 / 3) (c := 1)
        (hg_norm_int.mono_set hsub023) (hg_norm_int.mono_set hsub23)
      linarith
    linarith [hmono2, hsum_g, hnonneg_g'']
  have hcs_g : ∫ t in (0 : ℝ)..1, ‖g t‖ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) := by
    simpa using intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq zero_le_one hg.1.isInL2Interval
  have hcs_g'' : ∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ ≤
      Real.sqrt (∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ ^ 2) := by
    simpa using intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq zero_le_one
      (TauCeti.isInL2Interval_iff.2 hg.2.memLp_deriv)
  set B : ℝ := 9 * (Real.sqrt (∫ u in (0 : ℝ)..1, ‖deriv (deriv g) u‖ ^ 2) +
    Real.sqrt (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2))
  have hB_nonneg : 0 ≤ B := by positivity
  have hsq_bound : ∫ x in (0 : ℝ)..1, ‖deriv g x‖ ^ 2 ≤ B ^ 2 := by
    have hderiv_sq_int : IntervalIntegrable (fun x ↦ ‖deriv g x‖ ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hg.2.isInL2Interval).2
    have hmono := intervalIntegral.integral_mono_on zero_le_one hderiv_sq_int
      (intervalIntegrable_const (c := B ^ 2)) fun x hx ↦ by
        have h1 : ‖deriv g x‖ ≤ B := by linarith [hpt x hx, hcs_g, hcs_g'']
        exact sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB_nonneg]; exact h1)
    simpa using hmono
  exact (Real.sqrt_le_sqrt hsq_bound).trans_eq (Real.sqrt_sq hB_nonneg)

/-- Affine rescaling `t ↦ c + h * t` commutes with `deriv` unconditionally for `h ≠ 0`. -/
private lemma deriv_comp_affine_eq {c h : ℝ} (_hh : h ≠ 0) (f : ℝ → ℂ) (t : ℝ) :
    deriv (fun s ↦ f (c + h * s)) t = (h : ℂ) * deriv f (c + h * t) := by
  have h1 : deriv (fun s ↦ (fun y ↦ f (c + y)) (h * s)) t =
      h • deriv (fun y ↦ f (c + y)) (h * t) :=
    deriv_comp_mul_left h (fun y ↦ f (c + y)) t
  simpa only [deriv_comp_const_add, Complex.real_smul] using h1

/-- Domain-scaled interval `H²(c, d; ℂ)` interpolation inequality: there exists `K > 0`
(explicitly `K = 9`) such that for all `c d : ℝ` with `c < d` and all `f : ℝ → ℂ` with
`IsInH2Interval c d f`, `√(∫ x in c..d, ‖deriv f x‖ ^ 2)` is bounded by
`K * ((d - c) * √(∫ x in c..d, ‖deriv (deriv f) x‖ ^ 2) +`
`(d - c)⁻¹ * √(∫ x in c..d, ‖f x‖ ^ 2))`. -/
theorem h2_interval_deriv_norm_le :
    ∃ K > 0, ∀ {c d : ℝ}, c < d → ∀ {f : ℝ → ℂ}, IsInH2Interval c d f →
      Real.sqrt (∫ x in c..d, ‖deriv f x‖ ^ 2) ≤
        K * ((d - c) * Real.sqrt (∫ x in c..d, ‖deriv (deriv f) x‖ ^ 2) +
          (d - c)⁻¹ * Real.sqrt (∫ x in c..d, ‖f x‖ ^ 2)) := by
  refine ⟨9, by norm_num, fun {c d} hcd {f} hf ↦ ?_⟩
  set h : ℝ := d - c
  have hh_pos : 0 < h := sub_pos.2 hcd
  have hh_ne : h ≠ 0 := hh_pos.ne'
  let g : ℝ → ℂ := fun t ↦ f (c + h * t)
  have hmaps : MapsTo (fun t : ℝ ↦ c + h * t) (Icc 0 1) (Icc c d) := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2, show c + h = d by dsimp only [h]; ring]⟩
  have hdg : deriv g = fun t ↦ (h : ℂ) * deriv f (c + h * t) :=
    funext (deriv_comp_affine_eq hh_ne f)
  have hddg : deriv (deriv g) = fun t ↦ ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) (c + h * t) := by
    ext t; rw [hdg, deriv_const_mul_field, deriv_comp_affine_eq hh_ne (deriv f) t,
      ← mul_assoc, ← Complex.ofReal_mul, sq]
  have h_isInH1_rescaled : ∀ {u : ℝ → ℂ}, TauCeti.IsInH1Interval c d u →
      TauCeti.IsInH1Interval 0 1 (fun t ↦ u (c + h * t)) := by
    intro u hu
    have hdu_int2 : IntervalIntegrable (fun x ↦ ‖deriv u x‖ ^ 2) volume c d := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le]
      exact (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv)).2
    have hmeas_du : AEStronglyMeasurable (fun t ↦ (h : ℂ) * deriv u (c + h * t))
        (volume.restrict (Ioo 0 1)) := by
      rcases hu.memLp_deriv.aestronglyMeasurable with ⟨w, hw_meas, hw_ae⟩
      refine ⟨fun t ↦ (h : ℂ) * w (c + h * t),
        stronglyMeasurable_const.mul (hw_meas.comp_measurable
          (continuous_const.add (continuous_const.mul continuous_id)).measurable), ?_⟩
      have hqmp : MeasureTheory.QuasiMeasurePreserving (fun t : ℝ ↦ c + h * t) volume volume :=
        ⟨by fun_prop, MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
          rw [MeasureTheory.Measure.map_apply (by fun_prop) hs]
          have hpre : (fun t : ℝ ↦ c + h * t) ⁻¹' s =
              (fun t : ℝ ↦ h * t) ⁻¹' ((fun u ↦ c + u) ⁻¹' s) := rfl
          rw [hpre, Real.volume_preimage_mul_left hh_ne,
            (MeasureTheory.measurePreserving_add_left volume c).measure_preimage
              hs.nullMeasurableSet, hs0, mul_zero]⟩
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.2 (hqmp.preimage_null
        (ae_iff.1 ((ae_restrict_iff' measurableSet_Ioo).1 hw_ae)))] with t ht ht01
      have ht' : c + h * t ∈ Ioo c d → deriv u (c + h * t) = w (c + h * t) := not_not.1 ht
      exact congr_arg ((h : ℂ) * ·) (ht' ⟨by nlinarith [ht01.1],
        by nlinarith [ht01.2, show c + h = d by dsimp only [h]; ring]⟩)
    have hmem_du : MemLp (fun t ↦ (h : ℂ) * deriv u (c + h * t)) 2 (volume.restrict (Ioo 0 1)) := by
      rw [← TauCeti.isInL2Interval_iff, TauCeti.isInL2Interval_iff_integrableOn_norm_sq]
      refine ⟨hmeas_du, ?_⟩
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hcomp2 := (IntervalIntegrable.comp_mul_left (c := h)
        (IntervalIntegrable.comp_add_left hdu_int2 c)).const_mul (h ^ 2)
      simpa only [sub_self, zero_div, show d - c = h from rfl, div_self hh_ne, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos, mul_pow] using hcomp2
    refine TauCeti.isInH1Interval_of_integral_eq_sub
      (hu.continuousOn.comp (by fun_prop) hmaps) hmem_du fun t ht ↦ ?_
    have hcomp := intervalIntegral.integral_comp_mul_add (fun x ↦ deriv u x) hh_ne c
      (a := 0) (b := t)
    simp_rw [add_comm (h * _) c] at hcomp
    simp only [mul_zero, add_zero, Complex.real_smul] at hcomp
    have hmul : ∫ s in (0 : ℝ)..t, (h : ℂ) * deriv u (c + h * s) =
        ∫ x in c..(c + h * t), deriv u x := by
      rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hh_ne, Complex.ofReal_one, one_mul]
    simpa only [mul_zero, add_zero] using
      hmul.trans (hu.integral_deriv_eq_sub (left_mem_Icc.2 hcd.le) (hmaps (Ioo_subset_Icc_self ht)))
  have hg2 : IsInH2Interval 0 1 g :=
    ⟨h_isInH1_rescaled hf.1, by rw [hdg]; exact (h_isInH1_rescaled hf.2).const_smul (h : ℂ)⟩
  have haff : ∀ φ : ℝ → ℝ, ∫ t in (0 : ℝ)..1, φ (c + h * t) = h⁻¹ * ∫ x in c..d, φ x := fun φ ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_add φ hh_ne c (a := 0) (b := 1)
    simp_rw [add_comm (h * _) c] at hcomp
    simpa only [mul_zero, add_zero, mul_one, show c + h = d by dsimp only [h]; ring,
      smul_eq_mul] using hcomp
  have hscale0 : ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 = h⁻¹ * ∫ x in c..d, ‖f x‖ ^ 2 :=
    haff (fun x ↦ ‖f x‖ ^ 2)
  have hscale1 : ∫ t in (0 : ℝ)..1, ‖deriv g t‖ ^ 2 = h * ∫ x in c..d, ‖deriv f x‖ ^ 2 := by
    have heq : (fun t ↦ ‖deriv g t‖ ^ 2) = fun t ↦ h ^ 2 * ‖deriv f (c + h * t)‖ ^ 2 := by
      ext t; rw [hdg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos, mul_pow]
    rw [heq, intervalIntegral.integral_const_mul, haff (fun x ↦ ‖deriv f x‖ ^ 2)]
    field_simp [hh_ne]
  have hscale2 : ∫ t in (0 : ℝ)..1, ‖deriv (deriv g) t‖ ^ 2 =
      h ^ 3 * ∫ x in c..d, ‖deriv (deriv f) x‖ ^ 2 := by
    have heq : (fun t ↦ ‖deriv (deriv g) t‖ ^ 2) =
        fun t ↦ h ^ 4 * ‖deriv (deriv f) (c + h * t)‖ ^ 2 := by
      ext t; rw [hddg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg h)]; ring
    rw [heq, intervalIntegral.integral_const_mul, haff (fun x ↦ ‖deriv (deriv f) x‖ ^ 2)]
    field_simp [hh_ne]
  have hunit := h2_unit_interval_deriv_norm_le hg2
  rw [hscale0, hscale1, hscale2, Real.sqrt_mul hh_pos.le,
    Real.sqrt_mul (pow_nonneg hh_pos.le 3), Real.sqrt_mul (inv_nonneg.2 hh_pos.le),
    Real.sqrt_inv] at hunit
  have hpow3 : Real.sqrt (h ^ 3) = Real.sqrt h * h := by
    rw [show h ^ 3 = h * h ^ 2 by ring, Real.sqrt_mul hh_pos.le, Real.sqrt_sq hh_pos.le]
  have h_inv : (Real.sqrt h)⁻¹ = Real.sqrt h * h⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hh_ne]; nth_rw 2 [← Real.mul_self_sqrt hh_pos.le]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hh_pos).ne', one_mul]
  rw [hpow3, h_inv] at hunit
  exact (mul_le_mul_iff_of_pos_left (Real.sqrt_pos.2 hh_pos)).1
    (by linarith [hunit] : Real.sqrt h * Real.sqrt (∫ x in c..d, ‖deriv f x‖ ^ 2) ≤
      Real.sqrt h * (9 * (h * Real.sqrt (∫ x in c..d, ‖deriv (deriv f) x‖ ^ 2) +
        h⁻¹ * Real.sqrt (∫ x in c..d, ‖f x‖ ^ 2))))

/-- Counterexample against omitting the outer parentheses in the `H²(c, d; ℂ)` interpolation
inequality: without outer parentheses around `(d - c) ‖f''‖ + (d - c)⁻¹ ‖f‖`, taking `c = 0`,
`d = 1`, and `f x = ((x - 1 / 2 : ℝ) : ℂ)` yields `IsInH2Interval 0 1 f`,
`deriv (deriv f) = 0`, `√(∫_0^1 ‖deriv f‖²) = 1`, and `√(∫_0^1 ‖f‖²) = √(1 / 12) < 1`. -/
theorem h2_interval_deriv_norm_missing_parens_counterexample :
    ¬ ∃ K : ℝ, ∀ {c d : ℝ}, c < d → ∀ {f : ℝ → ℂ}, IsInH2Interval c d f →
      Real.sqrt (∫ x in c..d, ‖deriv f x‖ ^ 2) ≤
        K * (d - c) * Real.sqrt (∫ x in c..d, ‖deriv (deriv f) x‖ ^ 2) +
          (d - c)⁻¹ * Real.sqrt (∫ x in c..d, ‖f x‖ ^ 2) := by
  rintro ⟨K, hK⟩
  let f : ℝ → ℂ := fun x ↦ ((x - 1 / 2 : ℝ) : ℂ)
  have hf_cd : ContDiff ℝ 2 f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf_h2 : IsInH2Interval 0 1 f := isInH2Interval_of_contDiff hf_cd
  have hdf : deriv f = fun _ ↦ (1 : ℂ) := by
    ext x
    have hd : HasDerivAt f (1 : ℂ) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).sub_const (1 / 2 : ℝ))).congr_deriv (by simp)
    exact hd.deriv
  have hddf : deriv (deriv f) = 0 := by
    ext x; rw [hdf]; simp
  have h1 : ∫ x in (0 : ℝ)..1, ‖deriv f x‖ ^ 2 = 1 := by simp [hdf]
  have h2 : ∫ x in (0 : ℝ)..1, ‖deriv (deriv f) x‖ ^ 2 = 0 := by simp [hddf]
  have h0 : ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 = 1 / 12 := by
    have heq : (fun x : ℝ ↦ ‖f x‖ ^ 2) = fun x : ℝ ↦ (x - 1 / 2) ^ 2 := by
      ext x; dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 2), integral_pow]
    norm_num
  have hineq := hK zero_lt_one hf_h2
  rw [h1, h2, h0] at hineq
  norm_num at hineq
  have hlt : 1 < Real.sqrt 12 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [inv_lt_one_of_one_lt₀ hlt]

end Interpolation

end Papers.arxiv_2111_06431
