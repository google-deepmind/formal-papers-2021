module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.FilteredNoiseMoments

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Sample Autocovariance and Pairwise Centered Fourth-Moment Covariance Identity

This module defines the sample lag-`τ` autocovariance estimator `sampleAutocovariance`, proves
absolute summability of the two-sided Bartlett autocovariance series, and establishes the exact
pairwise fourth-cumulant and autocovariance identity `cov_causalLinearProcess_pair_eq` underlying
Lemma B.18 of `arXiv:2112.10319v2`.

## Main declarations

- `FIRLeastSquares.sampleAutocovariance`, `FIRLeastSquares.sampleAutocovariance_def`,
  `FIRLeastSquares.sampleAutocovariance_apply`:
  sample lag-`τ` autocovariance estimator `N⁻¹ ∑_{t=1}^N x(t) x(t + τ)`.
- `FIRLeastSquares.summable_bartlett_autocovariance_series`:
  absolute summability over `ℤ` of `γ(i) γ(i + τ - τ') + γ(i + τ) γ(i - τ')`.
- `FIRLeastSquares.filterZ`, `FIRLeastSquares.summable_abs_filterZ`,
  `FIRLeastSquares.inputAutocovariance_eq_tsum_filterZ`:
  zero-extended two-sided causal filter and `ℤ`-series representation of `inputAutocovariance`.
- `FIRLeastSquares.cov_causalLinearProcess_pair_eq`:
  exact covariance between `x(t) x(t + τ) - γ(τ)` and `x(s) x(s + τ') - γ(τ')`.

## Source correspondence

- Appendix B, Lemma B.18 (`\label{lemma:properties of covariance function of filtered white noise}`,
  lines 1647–1671): `sampleAutocovariance`, `summable_bartlett_autocovariance_series`,
  `cov_causalLinearProcess_pair_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-- Sample lag-`τ` autocovariance estimator
`γ̂(τ) = N⁻¹ ∑_{t=1}^N x(t) x(t + τ)` of a discrete-time process `x : ℤ → Ω → ℝ`. -/
noncomputable def sampleAutocovariance {Ω : Type*} (x : ℤ → Ω → ℝ) (N : ℕ) (τ : ℤ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), x t ω * x (t + τ) ω

lemma sampleAutocovariance_def {Ω : Type*} (x : ℤ → Ω → ℝ) :
    sampleAutocovariance x =
      fun (N : ℕ) (τ : ℤ) (ω : Ω) ↦
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), x t ω * x (t + τ) ω := rfl

@[simp, grind =]
lemma sampleAutocovariance_apply {Ω : Type*} (x : ℤ → Ω → ℝ) (N : ℕ) (τ : ℤ) (ω : Ω) :
    sampleAutocovariance x N τ ω =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), x t ω * x (t + τ) ω := rfl

/-- Absolute summability over `ℤ` of the Bartlett autocovariance series
`γ(i) γ(i + τ - τ') + γ(i + τ) γ(i - τ')` for causal filtered white noise with absolutely summable
impulse response `h`. -/
theorem summable_bartlett_autocovariance_series {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|))
    (σ_w_sq : ℝ) (τ τ' : ℤ) :
    Summable (fun i : ℤ ↦
      |inputAutocovariance σ_w_sq h i * inputAutocovariance σ_w_sq h (i + τ - τ') +
        inputAutocovariance σ_w_sq h (i + τ) * inputAutocovariance σ_w_sq h (i - τ')|) := by
  let M : ℝ := |σ_w_sq| * (∑' k : ℕ, |h k|) ^ 2
  have hγ_sum := summable_abs_inputAutocovariance hh σ_w_sq
  have h1 : Summable (fun i : ℤ ↦ |inputAutocovariance σ_w_sq h i| * M) := hγ_sum.mul_right M
  have hshift : Summable (fun i : ℤ ↦ |inputAutocovariance σ_w_sq h (i + τ)| * M) :=
    (Equiv.summable_iff (Equiv.addRight τ)).mpr h1
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) (h1.add hshift)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_inputAutocovariance_le hh σ_w_sq _) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_inputAutocovariance_le hh σ_w_sq _) (abs_nonneg _)

section BartlettHelpers

/-- Zero-extended two-sided impulse response `h(m)` for `m ≥ 0` and `0` for `m < 0`. -/
def filterZ (h : ℕ → ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then h m.toNat else 0

lemma filterZ_def (h : ℕ → ℝ) :
    filterZ h = fun m : ℤ ↦ if 0 ≤ m then h m.toNat else 0 := rfl

@[simp, grind =]
lemma filterZ_apply (h : ℕ → ℝ) (m : ℤ) :
    filterZ h m = if 0 ≤ m then h m.toNat else 0 := rfl

private lemma hZ_natCast (h : ℕ → ℝ) (k : ℕ) : filterZ h (k : ℤ) = h k := by
  simp [filterZ]

private lemma hZ_of_neg (h : ℕ → ℝ) {m : ℤ} (hm : m < 0) : filterZ h m = 0 := by
  simp [filterZ, not_le.mpr hm]

/-- Absolute summability over `ℤ` of the zero-extended causal filter `filterZ h`. -/
theorem summable_abs_filterZ {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) :
    Summable (fun m : ℤ ↦ |filterZ h m|) := by
  refine Summable.of_nat_of_neg_add_one (hh.congr fun k ↦ by simp [filterZ]) ?_
  exact summable_zero.congr fun k ↦ by rw [hZ_of_neg h (by omega), abs_zero]

/-- Two-sided `ℤ`-series representation of `inputAutocovariance σ_w_sq h τ`. -/
theorem inputAutocovariance_eq_tsum_filterZ {h : ℕ → ℝ}
    (hh : Summable (fun k : ℕ ↦ |h k|)) (σ_w_sq : ℝ) (τ : ℤ) :
    inputAutocovariance σ_w_sq h τ =
      σ_w_sq * ∑' m : ℤ, filterZ h m * filterZ h (m + τ) := by
  have hnonneg : ∀ n : ℕ,
      (∑' m : ℤ, filterZ h m * filterZ h (m + (n : ℤ))) = ∑' k : ℕ, h k * h (k + n) := by
    intro n
    have hnat : (fun k : ℕ ↦ filterZ h k * filterZ h ((k : ℤ) + (n : ℤ))) =
        fun k : ℕ ↦ h k * h (k + n) := by
      ext k
      rw [hZ_natCast, show (k : ℤ) + (n : ℤ) = ((k + n : ℕ) : ℤ) by push_cast; rfl, hZ_natCast]
    have hneg : ∀ k : ℕ,
        filterZ h (-(k + 1 : ℤ)) * filterZ h (-(k + 1 : ℤ) + (n : ℤ)) = 0 := fun k ↦ by
      rw [hZ_of_neg h (by omega), zero_mul]
    rw [tsum_of_nat_of_neg_add_one (hnat ▸ summable_mul_shift hh n)
      (summable_zero.congr fun k ↦ (hneg k).symm),
      hnat, tsum_congr hneg, tsum_zero, add_zero]
  rcases le_or_gt 0 τ with hτ | hτ
  · have heq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hτ).symm
    rw [inputAutocovariance_apply, ← hnonneg τ.natAbs, ← heq]
  · rw [inputAutocovariance_apply, ← hnonneg τ.natAbs]
    congr 1
    have h1 := Equiv.tsum_eq (Equiv.subRight τ) (fun m : ℤ ↦ filterZ h m * filterZ h (m + τ))
    rw [← h1]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.subRight_apply, sub_add_cancel, mul_comm,
      show m - τ = m + (τ.natAbs : ℤ) by omega]

/-- Exact covariance identity for a single centered 4-factor white-noise product:
for independent zero-mean variables `(w_u)` with second moment `σ²` and fourth moment `ε σ⁴`,
`𝔼[(w_a w_b - 𝔼[w_a w_b]) (w_c w_d - 𝔼[w_c w_d])]` equals
`(ε - 3) σ⁴ 1_{a=b=c=d} + σ⁴ (1_{a=c ∧ b=d} + 1_{a=d ∧ b=c})`. -/
private lemma integral_centered_pair_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℤ → Ω → ℝ} {σ_w_sq ε : ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hw_sq : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P = σ_w_sq)
    (hw_mem4 : ∀ t : ℤ, MemLp (w t) 4 P)
    (hw_fourth : ∀ t : ℤ, ∫ ω, (w t ω) ^ 4 ∂P = ε * σ_w_sq ^ 2)
    (a b c d : ℤ) :
    ∫ ω, (w a ω * w b ω - (if a = b then σ_w_sq else 0)) *
        (w c ω * w d ω - (if c = d then σ_w_sq else 0)) ∂P =
      (if a = b ∧ b = c ∧ c = d then (ε - 3) * σ_w_sq ^ 2 else 0) +
        (if a = c ∧ b = d then σ_w_sq ^ 2 else 0) +
        (if a = d ∧ b = c then σ_w_sq ^ 2 else 0) := by
  classical
  have hw_mem2 : ∀ t : ℤ, MemLp (w t) 2 P := fun t ↦ (hw_mem4 t).mono_exponent (by norm_num)
  have hmean_pair : ∀ u v : ℤ, ∫ ω, w u ω * w v ω ∂P = if u = v then σ_w_sq else 0 := fun u v ↦ by
    by_cases huv : u = v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h, huv, ← hw_sq v]
      congr 1; ext ω; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
        (hw_ind.indepFun huv).integral_fun_mul_eq_mul_integral
          (hw_mem2 u).aestronglyMeasurable (hw_mem2 v).aestronglyMeasurable,
        hw_mean u, zero_mul]
  have hint_sq_prod : ∀ u v : ℤ, Integrable (fun ω ↦ (w u ω * w v ω) ^ 2) P := fun u v ↦ by
    have h4u : Integrable (fun ω ↦ (w u ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hw_mem4 u).integrable_norm_pow (by norm_num)
    have h4v : Integrable (fun ω ↦ (w v ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hw_mem4 v).integrable_norm_pow (by norm_num)
    have haesm : AEStronglyMeasurable (fun ω ↦ (w u ω * w v ω) ^ 2) P :=
      ((hw_mem4 u).aestronglyMeasurable.mul (hw_mem4 v).aestronglyMeasurable).pow 2
    refine (h4u.add h4v).mono' haesm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    dsimp only [Pi.add_apply]
    rw [show (w u ω) ^ 4 = ((w u ω) ^ 2) ^ 2 by ring,
      show (w v ω) ^ 4 = ((w v ω) ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg ((w u ω) ^ 2 - (w v ω) ^ 2)]
  have hmem2_prod : ∀ u v : ℤ, MemLp (fun ω ↦ w u ω * w v ω) 2 P := fun u v ↦
    (memLp_two_iff_integrable_sq
      ((hw_mem4 u).aestronglyMeasurable.mul (hw_mem4 v).aestronglyMeasurable)).mpr
        (hint_sq_prod u v)
  have hint4 : Integrable (fun ω ↦ (w a ω * w b ω) * (w c ω * w d ω)) P :=
    (hmem2_prod a b).integrable_mul (hmem2_prod c d)
  let m₁ : ℝ := if a = b then σ_w_sq else 0
  let m₂ : ℝ := if c = d then σ_w_sq else 0
  have hint_ab : Integrable (fun ω ↦ w a ω * w b ω) P := (hw_mem2 a).integrable_mul (hw_mem2 b)
  have hint_cd : Integrable (fun ω ↦ w c ω * w d ω) P := (hw_mem2 c).integrable_mul (hw_mem2 d)
  have hlhs : ∫ ω, (w a ω * w b ω - m₁) * (w c ω * w d ω - m₂) ∂P =
      (∫ ω, (w a ω * w b ω) * (w c ω * w d ω) ∂P) - m₁ * m₂ := by
    have hsub1 : Integrable (fun ω ↦
        (w a ω * w b ω) * (w c ω * w d ω) - m₂ * (w a ω * w b ω)) P :=
      hint4.sub (hint_ab.const_mul m₂)
    have hsub2 : Integrable (fun ω ↦
        (w a ω * w b ω) * (w c ω * w d ω) - m₂ * (w a ω * w b ω) -
          m₁ * (w c ω * w d ω)) P :=
      hsub1.sub (hint_cd.const_mul m₁)
    have hexp' : (fun ω ↦ (w a ω * w b ω - m₁) * (w c ω * w d ω - m₂)) =
        fun ω ↦ ((w a ω * w b ω) * (w c ω * w d ω) - m₂ * (w a ω * w b ω) -
          m₁ * (w c ω * w d ω)) + m₁ * m₂ := by ext ω; ring
    rw [hexp', integral_add hsub2 (integrable_const _),
      integral_sub hsub1 (hint_cd.const_mul m₁),
      integral_sub hint4 (hint_ab.const_mul m₂),
      integral_const_mul, integral_const_mul, hmean_pair a b, hmean_pair c d,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [m₁, m₂]; ring
  change ∫ ω, (w a ω * w b ω - m₁) * (w c ω * w d ω - m₂) ∂P = _
  rw [hlhs]
  -- Helper: if u ∉ {x, y, z}, then E[w u * w x * w y * w z] = 0
  have hsingle4 : ∀ u x y z : ℤ, u ≠ x → u ≠ y → u ≠ z →
      ∫ ω, w u ω * (w x ω * w y ω * w z ω) ∂P = 0 := by
    intro u x y z hux huy huz
    let S₁ : Finset ℤ := {u}
    let S₂ : Finset ℤ := {x, y, z}
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂, hux, huy, huz]
    have hblock := hw_ind.indepFun_finset₀ S₁ S₂ hdisj (fun s ↦ (hw_mem4 s).aemeasurable)
    let φ₁ : (S₁ → ℝ) → ℝ := fun g ↦ g ⟨u, by simp [S₁]⟩
    let φ₂ : (S₂ → ℝ) → ℝ := fun g ↦
      g ⟨x, by simp [S₂]⟩ * g ⟨y, by simp [S₂]⟩ * g ⟨z, by simp [S₂]⟩
    have hφ₁ : Measurable φ₁ := by dsimp only [φ₁]; fun_prop
    have hφ₂ : Measurable φ₂ := by dsimp only [φ₂]; fun_prop
    have hind := hblock.comp hφ₁ hφ₂
    have hl1 : φ₁ ∘ (fun ω (i : S₁) ↦ w i ω) = w u := rfl
    have hl2 : φ₂ ∘ (fun ω (i : S₂) ↦ w i ω) = fun ω ↦ w x ω * w y ω * w z ω := rfl
    rw [hl1, hl2] at hind
    rw [hind.integral_fun_mul_eq_mul_integral (hw_mem4 u).aestronglyMeasurable
      (((hw_mem4 x).aestronglyMeasurable.mul (hw_mem4 y).aestronglyMeasurable).mul
        (hw_mem4 z).aestronglyMeasurable), hw_mean u, zero_mul]
  -- Helper: if u ≠ v, E[w u^2 * w v^2] = σ_w_sq ^ 2
  have hpair_sq : ∀ u v : ℤ, u ≠ v → ∫ ω, (w u ω) ^ 2 * (w v ω) ^ 2 ∂P = σ_w_sq ^ 2 := by
    intro u v huv
    have hind_sq : IndepFun (fun ω ↦ (w u ω) ^ 2) (fun ω ↦ (w v ω) ^ 2) P :=
      (hw_ind.indepFun huv).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hind_sq.integral_fun_mul_eq_mul_integral
      ((hw_mem2 u).aestronglyMeasurable.pow 2) ((hw_mem2 v).aestronglyMeasurable.pow 2),
      hw_sq u, hw_sq v, sq]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        have heq4 : (fun ω ↦ (w a ω * w a ω) * (w a ω * w a ω)) = fun ω ↦ (w a ω) ^ 4 := by
          ext ω; ring
        rw [heq4, hw_fourth a]
        simp [m₁, m₂]; ring
      · have heq22 : (fun ω ↦ (w a ω * w a ω) * (w c ω * w c ω)) =
            fun ω ↦ (w a ω) ^ 2 * (w c ω) ^ 2 := by ext ω; ring
        rw [heq22, hpair_sq a c hac]
        simp [m₁, m₂, hac, sq]
    · -- a = b, c ≠ d: at least one of c, d is ≠ a, so singleton!
      have h0 : ∫ ω, (w a ω * w a ω) * (w c ω * w d ω) ∂P = 0 := by
        by_cases hca : c = a
        · have hda : d ≠ a := fun h ↦ hcd (hca.trans h.symm)
          have hrw : (fun ω ↦ (w a ω * w a ω) * (w c ω * w d ω)) =
              fun ω ↦ w d ω * (w a ω * w a ω * w c ω) := by ext ω; ring
          rw [hrw, hsingle4 d a a c hda hda (Ne.symm hcd)]
        · have hrw : (fun ω ↦ (w a ω * w a ω) * (w c ω * w d ω)) =
              fun ω ↦ w c ω * (w a ω * w a ω * w d ω) := by ext ω; ring
          rw [hrw, hsingle4 c a a d hca hca hcd]
      rw [h0]
      have h1 : ¬(a = c ∧ a = d) := fun ⟨h1, h2⟩ ↦ hcd (h1.symm.trans h2)
      have h2 : ¬(a = d ∧ a = c) := fun ⟨h1, h2⟩ ↦ hcd (h2.symm.trans h1)
      simp [m₁, m₂, hcd, h1, h2]
  · -- a ≠ b
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        have heq22 : (fun ω ↦ (w a ω * w b ω) * (w a ω * w b ω)) =
            fun ω ↦ (w a ω) ^ 2 * (w b ω) ^ 2 := by ext ω; ring
        rw [heq22, hpair_sq a b hab]
        have hnot : ¬(a = b ∧ b = a) := fun h ↦ hab h.1
        simp [m₁, m₂, hab]
      · have hba : b ≠ a := Ne.symm hab
        have hrw : (fun ω ↦ (w a ω * w b ω) * (w a ω * w d ω)) =
            fun ω ↦ w b ω * (w a ω * w a ω * w d ω) := by ext ω; ring
        rw [hrw, hsingle4 b a a d hba hba hbd]
        have hnot : ¬(a = d ∧ b = a) := fun h ↦ hab h.2.symm
        simp [m₁, hab, hbd, hnot]
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          have heq22 : (fun ω ↦ (w a ω * w b ω) * (w b ω * w a ω)) =
              fun ω ↦ (w a ω) ^ 2 * (w b ω) ^ 2 := by ext ω; ring
          rw [heq22, hpair_sq a b hab]
          simp [m₁, m₂, hab]
        · have hba : b ≠ a := Ne.symm hab
          have hrw : (fun ω ↦ (w a ω * w b ω) * (w c ω * w a ω)) =
              fun ω ↦ w b ω * (w a ω * w c ω * w a ω) := by ext ω; ring
          rw [hrw, hsingle4 b a c a hba hbc hba]
          simp [m₁, hab, hac, hbc]
      · have hrw : (fun ω ↦ (w a ω * w b ω) * (w c ω * w d ω)) =
            fun ω ↦ w a ω * (w b ω * w c ω * w d ω) := by ext ω; ring
        rw [hrw, hsingle4 a b c d hab hac had]
        simp [m₁, hab, hac, had]

/-- Exact covariance identity between two centered causal-filter quadratic terms at lag `i = t - s`:
`𝔼[(x_t x_{t+τ} - γ(τ)) (x_s x_{s+τ'} - γ(τ'))] =
  (ε - 3) σ_w⁴ (∑_{k : ℤ} filterZ h k * filterZ h (k + τ) * filterZ h (k - i) *
    filterZ h (k - i + τ'))
  + (γ(i) γ(i + τ - τ') + γ(i + τ) γ(i - τ'))`. -/
theorem cov_causalLinearProcess_pair_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℤ → Ω → ℝ} {σ_w_sq ε : ℝ}
    (hw_ind : iIndepFun w P) (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hw_sq : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P = σ_w_sq)
    (hw_mem4 : ∀ t : ℤ, MemLp (w t) 4 P)
    (hw_fourth : ∀ t : ℤ, ∫ ω, (w t ω) ^ 4 ∂P = ε * σ_w_sq ^ 2)
    {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|))
    (t s τ τ' : ℤ) :
    let x := causalLinearProcess h w
    let γ := inputAutocovariance σ_w_sq h
    let i := t - s
    ∫ ω, (x t ω * x (t + τ) ω - γ τ) * (x s ω * x (s + τ') ω - γ τ') ∂P =
      (ε - 3) * σ_w_sq ^ 2 *
        (∑' k : ℤ, filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')) +
      (γ i * γ (i + τ - τ') + γ (i + τ) * γ (i - τ')) := by
  classical
  intro x γ i
  have hw_mem2 : ∀ u : ℤ, MemLp (w u) 2 P := fun u ↦ (hw_mem4 u).mono_exponent (by norm_num)
  have hσ_nn : 0 ≤ σ_w_sq := (integral_nonneg fun _ ↦ sq_nonneg _).trans_eq (hw_sq 0)
  have hw_wn : IsWhiteNoise w σ_w_sq P := by
    refine ⟨hw_mem2, hw_mean, fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [variance_eq_integral (hw_mem2 u).aemeasurable, hw_mean u]
      simpa using hw_sq u
    · rw [covariance_eq_sub (hw_mem2 u) (hw_mem2 v), hw_mean u, hw_mean v, mul_zero, sub_zero]
      simp only [Pi.mul_apply]
      rw [(hw_ind.indepFun huv).integral_fun_mul_eq_mul_integral
        (hw_mem2 u).aestronglyMeasurable (hw_mem2 v).aestronglyMeasurable,
        hw_mean u, zero_mul]
  let hL : ℕ → ℤ → ℝ := fun L m ↦ if 0 ≤ m ∧ m < (L : ℤ) then h m.toNat else 0
  have hhL_eq : ∀ L (k : ℕ), k < L → hL L (k : ℤ) = h k := fun L k hk ↦ by
    simp [hL, hk]
  have hhL_zero : ∀ (L : ℕ) (m : ℤ), ¬(0 ≤ m ∧ m < (L : ℤ)) → hL L m = 0 := fun L m hm ↦ by
    simp [hL, hm]
  have hhL_abs_le : ∀ (L : ℕ) (m : ℤ), |hL L m| ≤ |filterZ h m| := fun L m ↦ by
    by_cases hm : 0 ≤ m ∧ m < (L : ℤ)
    · simp [hL, filterZ, hm.1, hm.2]
    · rw [hhL_zero L m hm, abs_zero]; exact abs_nonneg _
  have hhL_tend : ∀ m : ℤ, Tendsto (fun L ↦ hL L m) atTop (𝓝 (filterZ h m)) := fun m ↦ by
    by_cases hm0 : 0 ≤ m
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop m.toNat] with L hLgt
      have hmL : m < (L : ℤ) := by omega
      simp [hL, filterZ, hm0, hmL]
    · simp [hL, filterZ, hm0]
  let xL : ℕ → ℤ → Ω → ℝ := fun L u ω ↦ ∑ k ∈ Finset.range L, h k * w (u - (k : ℤ)) ω
  let Y₁L : ℕ → Ω → ℝ := fun L ω ↦
    xL L t ω * xL L (t + τ) ω - ∫ ω', xL L t ω' * xL L (t + τ) ω' ∂P
  let Y₂L : ℕ → Ω → ℝ := fun L ω ↦
    xL L s ω * xL L (s + τ') ω - ∫ ω', xL L s ω' * xL L (s + τ') ω' ∂P
  let Y₁ : Ω → ℝ := fun ω ↦ x t ω * x (t + τ) ω - γ τ
  let Y₂ : Ω → ℝ := fun ω ↦ x s ω * x (s + τ') ω - γ τ'
  have htrunc_eval : ∀ L : ℕ, ∫ ω, Y₁L L ω * Y₂L L ω ∂P =
      (ε - 3) * σ_w_sq ^ 2 *
        (∑' k : ℤ, hL L k * hL L (k + τ) * hL L (k - i) * hL L (k - i + τ')) +
      ((σ_w_sq * ∑' k : ℤ, hL L k * hL L (k + i)) *
          (σ_w_sq * ∑' l : ℤ, hL L l * hL L (l + (i + τ - τ'))) +
        (σ_w_sq * ∑' k : ℤ, hL L k * hL L (k + (i + τ))) *
          (σ_w_sq * ∑' l : ℤ, hL L l * hL L (l + (i - τ')))) := by
    intro L
    let K : Finset ℕ := Finset.range L
    have hmean_pair : ∀ u v : ℤ, ∫ ω', w u ω' * w v ω' ∂P = if u = v then σ_w_sq else 0 :=
      fun u v ↦ by
        by_cases huv : u = v
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h, huv, ← hw_sq v]; congr 1; ext ω'; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
            hw_wn.integral_mul_eq_zero huv]
    have hY_expand : ∀ (u d : ℤ) (ω : Ω),
        (xL L u ω * xL L (u + d) ω - ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) =
          ∑ p ∈ K ×ˢ K, (h p.1 * h p.2) *
            (w (u - (p.1 : ℤ)) ω * w (u + d - (p.2 : ℤ)) ω -
              if u - (p.1 : ℤ) = u + d - (p.2 : ℤ) then σ_w_sq else 0) := by
      intro u d ω
      have hprod : ∀ ω' : Ω, xL L u ω' * xL L (u + d) ω' =
          ∑ p ∈ K ×ˢ K, (h p.1 * h p.2) * (w (u - (p.1 : ℤ)) ω' * w (u + d - (p.2 : ℤ)) ω') :=
        fun ω' ↦ by
          dsimp only [xL]
          rw [Finset.sum_mul, Finset.sum_product' K K
            (fun a b ↦ (h a * h b) * (w (u - (a : ℤ)) ω' * w (u + d - (b : ℤ)) ω'))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      have hint_p : ∀ p ∈ K ×ˢ K, Integrable (fun ω' ↦
          (h p.1 * h p.2) * (w (u - (p.1 : ℤ)) ω' * w (u + d - (p.2 : ℤ)) ω')) P :=
        fun p _ ↦ (((hw_mem2 _).integrable_mul (hw_mem2 _)).const_mul _)
      have hexp_int : ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P =
          ∑ p ∈ K ×ˢ K, (h p.1 * h p.2) *
            (if u - (p.1 : ℤ) = u + d - (p.2 : ℤ) then σ_w_sq else 0) := by
        simp_rw [hprod]
        rw [integral_finsetSum (K ×ˢ K) hint_p]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_const_mul, hmean_pair]
      rw [hprod ω, hexp_int, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    let Q := (K ×ˢ K) ×ˢ (K ×ˢ K)
    let β₁ : ℕ × ℕ → Ω → ℝ := fun p ω ↦
      w (t - (p.1 : ℤ)) ω * w (t + τ - (p.2 : ℤ)) ω -
        if t - (p.1 : ℤ) = t + τ - (p.2 : ℤ) then σ_w_sq else 0
    let β₂ : ℕ × ℕ → Ω → ℝ := fun q ω ↦
      w (s - (q.1 : ℤ)) ω * w (s + τ' - (q.2 : ℤ)) ω -
        if s - (q.1 : ℤ) = s + τ' - (q.2 : ℤ) then σ_w_sq else 0
    have hβ_mem2 : ∀ u v : ℤ, MemLp (fun ω ↦ w u ω * w v ω - if u = v then σ_w_sq else 0) 2 P :=
      fun u v ↦ by
        have h4u : Integrable (fun ω ↦ (w u ω) ^ 4) P := by
          simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
            (hw_mem4 u).integrable_norm_pow (by norm_num)
        have h4v : Integrable (fun ω ↦ (w v ω) ^ 4) P := by
          simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
            (hw_mem4 v).integrable_norm_pow (by norm_num)
        have haesm : AEStronglyMeasurable (fun ω ↦ w u ω * w v ω) P :=
          (hw_mem4 u).aestronglyMeasurable.mul (hw_mem4 v).aestronglyMeasurable
        have hint_sq : Integrable (fun ω ↦ (w u ω * w v ω) ^ 2) P := by
          refine (h4u.add h4v).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          dsimp only [Pi.add_apply]
          rw [show (w u ω) ^ 4 = ((w u ω) ^ 2) ^ 2 by ring,
            show (w v ω) ^ 4 = ((w v ω) ^ 2) ^ 2 by ring]
          nlinarith [sq_nonneg ((w u ω) ^ 2 - (w v ω) ^ 2)]
        exact ((memLp_two_iff_integrable_sq haesm).mpr hint_sq).sub (memLp_const _)
    have hprod_Q : ∀ ω : Ω, Y₁L L ω * Y₂L L ω =
        ∑ r ∈ Q, ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) * (β₁ r.1 ω * β₂ r.2 ω) := fun ω ↦ by
      dsimp only [Y₁L, Y₂L]
      rw [hY_expand t τ ω, hY_expand s τ' ω, Finset.sum_mul,
        Finset.sum_product' (K ×ˢ K) (K ×ˢ K)
          (fun p q ↦ ((h p.1 * h p.2) * (h q.1 * h q.2)) * (β₁ p ω * β₂ q ω))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hprod_Q]
    have hint_Q : ∀ r ∈ Q, Integrable
        (fun ω ↦ ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) * (β₁ r.1 ω * β₂ r.2 ω)) P :=
      fun r _ ↦ (((hβ_mem2 _ _).integrable_mul (hβ_mem2 _ _)).const_mul _)
    rw [integral_finsetSum Q hint_Q]
    have hterm_Q : ∀ r ∈ Q,
        ∫ ω, ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) * (β₁ r.1 ω * β₂ r.2 ω) ∂P =
          ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) *
            ((if t - (r.1.1 : ℤ) = t + τ - (r.1.2 : ℤ) ∧
                  t + τ - (r.1.2 : ℤ) = s - (r.2.1 : ℤ) ∧
                  s - (r.2.1 : ℤ) = s + τ' - (r.2.2 : ℤ) then (ε - 3) * σ_w_sq ^ 2 else 0) +
              (if t - (r.1.1 : ℤ) = s - (r.2.1 : ℤ) ∧
                  t + τ - (r.1.2 : ℤ) = s + τ' - (r.2.2 : ℤ) then σ_w_sq ^ 2 else 0) +
              (if t - (r.1.1 : ℤ) = s + τ' - (r.2.2 : ℤ) ∧
                  t + τ - (r.1.2 : ℤ) = s - (r.2.1 : ℤ) then σ_w_sq ^ 2 else 0)) := fun r _ ↦ by
      rw [integral_const_mul,
        integral_centered_pair_mul_eq hw_ind hw_mean hw_sq hw_mem4 hw_fourth]
    rw [Finset.sum_congr rfl hterm_Q]
    simp_rw [mul_add, Finset.sum_add_distrib]
    -- Now match each of the 3 finite sums to the corresponding `hL` tsum!
    -- Helper: ∑' m : ℤ, hL L m * g m = ∑ k ∈ K, h k * g (k : ℤ)
    have htsum_hL : ∀ g : ℤ → ℝ,
        (∑' m : ℤ, hL L m * g m) = ∑ k ∈ K, h k * g (k : ℤ) := fun g ↦ by
      let S_Z : Finset ℤ := K.image Nat.cast
      rw [tsum_eq_sum (s := S_Z) fun m hm ↦ by
        have hnot : ¬(0 ≤ m ∧ m < (L : ℤ)) := by
          rintro ⟨hm0, hmL⟩
          apply hm
          simp only [S_Z, K, Finset.mem_image, Finset.mem_range]
          exact ⟨m.toNat, by omega, Int.toNat_of_nonneg hm0⟩
        rw [hhL_zero L m hnot, zero_mul]]
      rw [Finset.sum_image fun a _ b _ hab ↦ Nat.cast_injective hab]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hhL_eq L k (Finset.mem_range.mp hk)]
    -- Helper: ∑ b ∈ K, h b * (if cond b then c else 0) when `cond b ↔ (b : ℤ) = target`:
    have hsum_K_eq : ∀ (target : ℤ) (c : ℝ),
        (∑ b ∈ K, h b * (if (b : ℤ) = target then c else 0)) = hL L target * c := fun target c ↦ by
      by_cases ht : 0 ≤ target ∧ target < (L : ℤ)
      · have hmem : target.toNat ∈ K := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single target.toNat]
        · have heq : (target.toNat : ℤ) = target := Int.toNat_of_nonneg ht.1
          simp [hL, ht.1, ht.2, heq]
        · intro b _ hbne
          have hne : (b : ℤ) ≠ target := fun h ↦ hbne (by omega)
          simp [hne]
        · intro hnot; exact absurd hmem hnot
      · rw [hhL_zero L target ht, zero_mul]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbL : b < L := Finset.mem_range.mp hb
        have hne : (b : ℤ) ≠ target := fun h ↦ ht ⟨by omega, by omega⟩
        simp [hne]
    -- Part A: the 4-cumulant sum
    have hsum1 : (∑ r ∈ Q, ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) *
        (if t - (r.1.1 : ℤ) = t + τ - (r.1.2 : ℤ) ∧
            t + τ - (r.1.2 : ℤ) = s - (r.2.1 : ℤ) ∧
            s - (r.2.1 : ℤ) = s + τ' - (r.2.2 : ℤ) then (ε - 3) * σ_w_sq ^ 2 else 0)) =
        (ε - 3) * σ_w_sq ^ 2 *
          (∑' k : ℤ, hL L k * hL L (k + τ) * hL L (k - i) * hL L (k - i + τ')) := by
      have hts : (∑' k : ℤ, hL L k * hL L (k + τ) * hL L (k - i) * hL L (k - i + τ')) =
          ∑ k ∈ K, h k * (hL L ((k : ℤ) + τ) * hL L ((k : ℤ) - i) *
            hL L ((k : ℤ) - i + τ')) := by
        simpa only [mul_assoc] using
          htsum_hL (fun k ↦ hL L (k + τ) * (hL L (k - i) * hL L (k - i + τ')))
      rw [hts, Finset.mul_sum]
      dsimp only [Q]
      have hspQ := Finset.sum_product' (K ×ˢ K) (K ×ˢ K) (fun p q ↦
        ((h p.1 * h p.2) * (h q.1 * h q.2)) *
          (if t - (p.1 : ℤ) = t + τ - (p.2 : ℤ) ∧ t + τ - (p.2 : ℤ) = s - (q.1 : ℤ) ∧
              s - (q.1 : ℤ) = s + τ' - (q.2 : ℤ) then (ε - 3) * σ_w_sq ^ 2 else 0))
      have hsp1 := Finset.sum_product' K K (fun k l ↦ ∑ q ∈ K ×ˢ K,
        ((h k * h l) * (h q.1 * h q.2)) *
          (if t - (k : ℤ) = t + τ - (l : ℤ) ∧ t + τ - (l : ℤ) = s - (q.1 : ℤ) ∧
              s - (q.1 : ℤ) = s + τ' - (q.2 : ℤ) then (ε - 3) * σ_w_sq ^ 2 else 0))
      rw [hspQ, hsp1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcond : ∀ (l k' l' : ℕ),
          (t - (k : ℤ) = t + τ - (l : ℤ) ∧
            t + τ - (l : ℤ) = s - (k' : ℤ) ∧
            s - (k' : ℤ) = s + τ' - (l' : ℤ)) ↔
          ((l : ℤ) = (k : ℤ) + τ ∧ (k' : ℤ) = (k : ℤ) - i ∧ (l' : ℤ) = (k : ℤ) - i + τ') := by
        intro l k' l'; dsimp only [i]; omega
      calc
        ∑ l ∈ K, ∑ q ∈ K ×ˢ K, ((h k * h l) * (h q.1 * h q.2)) *
            (if t - (k : ℤ) = t + τ - (l : ℤ) ∧ t + τ - (l : ℤ) = s - (q.1 : ℤ) ∧
                s - (q.1 : ℤ) = s + τ' - (q.2 : ℤ) then (ε - 3) * σ_w_sq ^ 2 else 0)
            = ∑ l ∈ K, h l * (if (l : ℤ) = (k : ℤ) + τ then
                (h k * (ε - 3) * σ_w_sq ^ 2) *
                  (∑ k' ∈ K, h k' * if (k' : ℤ) = (k : ℤ) - i then 1 else 0) *
                  (∑ l' ∈ K, h l' * if (l' : ℤ) = (k : ℤ) - i + τ' then 1 else 0) else 0) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_product' K K (fun k' l' ↦
                ((h k * h l) * (h k' * h l')) *
                  (if t - (k : ℤ) = t + τ - (l : ℤ) ∧ t + τ - (l : ℤ) = s - (k' : ℤ) ∧
                      s - (k' : ℤ) = s + τ' - (l' : ℤ) then (ε - 3) * σ_w_sq ^ 2 else 0))]
              by_cases hl : (l : ℤ) = (k : ℤ) + τ
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
                simp_rw [hcond, hl, true_and]
                have hinner : ∀ k' ∈ K, ∑ l' ∈ K, h k * h l * (h k' * h l') *
                    (if (k' : ℤ) = (k : ℤ) - i ∧ (l' : ℤ) = (k : ℤ) - i + τ' then
                      (ε - 3) * σ_w_sq ^ 2 else 0) =
                    (h l * (h k * ((ε - 3) * σ_w_sq ^ 2)) *
                      (h k' * if (k' : ℤ) = (k : ℤ) - i then 1 else 0)) *
                      (∑ l' ∈ K, h l' * if (l' : ℤ) = (k : ℤ) - i + τ' then 1 else 0) := by
                  intro k' _
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l' _ ↦ ?_
                  by_cases hk' : (k' : ℤ) = (k : ℤ) - i <;>
                    by_cases hl' : (l' : ℤ) = (k : ℤ) - i + τ' <;>
                    simp only [hk', hl', and_self, and_false, false_and, ↓reduceIte] <;> ring
                rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
                ring
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl, mul_zero]
                refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
                simp [hcond, hl]
        _ = (ε - 3) * σ_w_sq ^ 2 *
              (h k * (hL L ((k : ℤ) + τ) * hL L ((k : ℤ) - i) * hL L ((k : ℤ) - i + τ'))) := by
              rw [hsum_K_eq ((k : ℤ) + τ), hsum_K_eq ((k : ℤ) - i) 1,
                hsum_K_eq ((k : ℤ) - i + τ') 1]
              ring
    have hsum2 : (∑ r ∈ Q, ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) *
        (if t - (r.1.1 : ℤ) = s - (r.2.1 : ℤ) ∧
            t + τ - (r.1.2 : ℤ) = s + τ' - (r.2.2 : ℤ) then σ_w_sq ^ 2 else 0)) =
        (σ_w_sq * ∑' k : ℤ, hL L k * hL L (k + i)) *
          (σ_w_sq * ∑' l : ℤ, hL L l * hL L (l + (i + τ - τ'))) := by
      rw [htsum_hL (fun k' ↦ hL L (k' + i)), htsum_hL (fun l' ↦ hL L (l' + (i + τ - τ')))]
      have hcond1 : ∀ k k' : ℕ, t - (k : ℤ) = s - (k' : ℤ) ↔ (k : ℤ) = (k' : ℤ) + i := by
        intro k k'; dsimp only [i]; omega
      have hcond2 : ∀ l l' : ℕ,
          t + τ - (l : ℤ) = s + τ' - (l' : ℤ) ↔ (l : ℤ) = (l' : ℤ) + (i + τ - τ') := by
        intro l l'; dsimp only [i]; omega
      have h1_sum : (∑ k' ∈ K, h k' * hL L ((k' : ℤ) + i)) =
          ∑ k' ∈ K, ∑ k ∈ K, h k' * (h k * if (k : ℤ) = (k' : ℤ) + i then 1 else 0) := by
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [← Finset.mul_sum, hsum_K_eq ((k' : ℤ) + i) 1, mul_one]
      have h2_sum : (∑ l' ∈ K, h l' * hL L ((l' : ℤ) + (i + τ - τ'))) =
          ∑ l' ∈ K, ∑ l ∈ K, h l' * (h l * if (l : ℤ) = (l' : ℤ) + (i + τ - τ') then 1 else 0) := by
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [← Finset.mul_sum, hsum_K_eq ((l' : ℤ) + (i + τ - τ')) 1, mul_one]
      rw [h1_sum, h2_sum]
      dsimp only [Q]
      have hspQ := Finset.sum_product' (K ×ˢ K) (K ×ˢ K) (fun p q ↦
        ((h p.1 * h p.2) * (h q.1 * h q.2)) *
          (if t - (p.1 : ℤ) = s - (q.1 : ℤ) ∧ t + τ - (p.2 : ℤ) = s + τ' - (q.2 : ℤ) then
            σ_w_sq ^ 2 else 0))
      have hsp2 := Finset.sum_product' K K (fun k' l' ↦ ∑ p ∈ K ×ˢ K,
        ((h p.1 * h p.2) * (h k' * h l')) *
          (if t - (p.1 : ℤ) = s - (k' : ℤ) ∧ t + τ - (p.2 : ℤ) = s + τ' - (l' : ℤ) then
            σ_w_sq ^ 2 else 0))
      rw [hspQ, Finset.sum_comm, hsp2]
      have hprod_in : ∑ k' ∈ K, ∑ l' ∈ K, ∑ p ∈ K ×ˢ K,
          ((h p.1 * h p.2) * (h k' * h l')) *
            (if t - (p.1 : ℤ) = s - (k' : ℤ) ∧ t + τ - (p.2 : ℤ) = s + τ' - (l' : ℤ) then
              σ_w_sq ^ 2 else 0) =
          ∑ k' ∈ K, ∑ l' ∈ K, σ_w_sq ^ 2 *
            ((∑ k ∈ K, h k' * (h k * if (k : ℤ) = (k' : ℤ) + i then 1 else 0)) *
              (∑ l ∈ K, h l' * (h l * if (l : ℤ) = (l' : ℤ) + (i + τ - τ') then 1 else 0))) := by
        refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.sum_product' K K (fun k l ↦
          ((h k * h l) * (h k' * h l')) *
            (if t - (k : ℤ) = s - (k' : ℤ) ∧ t + τ - (l : ℤ) = s + τ' - (l' : ℤ) then
              σ_w_sq ^ 2 else 0))]
        have hterm2 : ∀ k ∈ K, ∑ l ∈ K, ((h k * h l) * (h k' * h l')) *
            (if t - (k : ℤ) = s - (k' : ℤ) ∧ t + τ - (l : ℤ) = s + τ' - (l' : ℤ) then
              σ_w_sq ^ 2 else 0) =
            (σ_w_sq ^ 2 * (h k' * (h k * if (k : ℤ) = (k' : ℤ) + i then 1 else 0))) *
              (∑ l ∈ K, h l' * (h l * if (l : ℤ) = (l' : ℤ) + (i + τ - τ') then 1 else 0)) := by
          intro k _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [hcond1 k k', hcond2 l l']
          by_cases hk : (k : ℤ) = (k' : ℤ) + i <;>
            by_cases hl : (l : ℤ) = (l' : ℤ) + (i + τ - τ') <;>
            simp only [hk, hl, and_self, and_false, false_and, ↓reduceIte] <;> ring
        rw [Finset.sum_congr rfl hterm2, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      rw [hprod_in]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    have hsum3 : (∑ r ∈ Q, ((h r.1.1 * h r.1.2) * (h r.2.1 * h r.2.2)) *
        (if t - (r.1.1 : ℤ) = s + τ' - (r.2.2 : ℤ) ∧
            t + τ - (r.1.2 : ℤ) = s - (r.2.1 : ℤ) then σ_w_sq ^ 2 else 0)) =
        (σ_w_sq * ∑' k : ℤ, hL L k * hL L (k + (i + τ))) *
          (σ_w_sq * ∑' l : ℤ, hL L l * hL L (l + (i - τ'))) := by
      rw [htsum_hL (fun k' ↦ hL L (k' + (i + τ))), htsum_hL (fun l' ↦ hL L (l' + (i - τ')))]
      have hcond1 : ∀ k l' : ℕ,
          t - (k : ℤ) = s + τ' - (l' : ℤ) ↔ (k : ℤ) = (l' : ℤ) + (i - τ') := by
        intro k l'; dsimp only [i]; omega
      have hcond2 : ∀ l k' : ℕ, t + τ - (l : ℤ) = s - (k' : ℤ) ↔ (l : ℤ) = (k' : ℤ) + (i + τ) := by
        intro l k'; dsimp only [i]; omega
      have h1_sum : (∑ k' ∈ K, h k' * hL L ((k' : ℤ) + (i + τ))) =
          ∑ k' ∈ K, ∑ l ∈ K, h k' * (h l * if (l : ℤ) = (k' : ℤ) + (i + τ) then 1 else 0) := by
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [← Finset.mul_sum, hsum_K_eq ((k' : ℤ) + (i + τ)) 1, mul_one]
      have h2_sum : (∑ l' ∈ K, h l' * hL L ((l' : ℤ) + (i - τ'))) =
          ∑ l' ∈ K, ∑ k ∈ K, h l' * (h k * if (k : ℤ) = (l' : ℤ) + (i - τ') then 1 else 0) := by
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [← Finset.mul_sum, hsum_K_eq ((l' : ℤ) + (i - τ')) 1, mul_one]
      rw [h1_sum, h2_sum]
      dsimp only [Q]
      have hspQ := Finset.sum_product' (K ×ˢ K) (K ×ˢ K) (fun p q ↦
        ((h p.1 * h p.2) * (h q.1 * h q.2)) *
          (if t - (p.1 : ℤ) = s + τ' - (q.2 : ℤ) ∧ t + τ - (p.2 : ℤ) = s - (q.1 : ℤ) then
            σ_w_sq ^ 2 else 0))
      have hsp3 := Finset.sum_product' K K (fun k' l' ↦ ∑ p ∈ K ×ˢ K,
        ((h p.1 * h p.2) * (h k' * h l')) *
          (if t - (p.1 : ℤ) = s + τ' - (l' : ℤ) ∧ t + τ - (p.2 : ℤ) = s - (k' : ℤ) then
            σ_w_sq ^ 2 else 0))
      rw [hspQ, Finset.sum_comm, hsp3]
      have hprod_in : ∑ k' ∈ K, ∑ l' ∈ K, ∑ p ∈ K ×ˢ K,
          ((h p.1 * h p.2) * (h k' * h l')) *
            (if t - (p.1 : ℤ) = s + τ' - (l' : ℤ) ∧ t + τ - (p.2 : ℤ) = s - (k' : ℤ) then
              σ_w_sq ^ 2 else 0) =
          ∑ k' ∈ K, ∑ l' ∈ K, σ_w_sq ^ 2 *
            ((∑ l ∈ K, h k' * (h l * if (l : ℤ) = (k' : ℤ) + (i + τ) then 1 else 0)) *
              (∑ k ∈ K, h l' * (h k * if (k : ℤ) = (l' : ℤ) + (i - τ') then 1 else 0))) := by
        refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.sum_product' K K (fun k l ↦
          ((h k * h l) * (h k' * h l')) *
            (if t - (k : ℤ) = s + τ' - (l' : ℤ) ∧ t + τ - (l : ℤ) = s - (k' : ℤ) then
              σ_w_sq ^ 2 else 0)), Finset.sum_comm]
        have hterm3 : ∀ l ∈ K, ∑ k ∈ K, ((h k * h l) * (h k' * h l')) *
            (if t - (k : ℤ) = s + τ' - (l' : ℤ) ∧ t + τ - (l : ℤ) = s - (k' : ℤ) then
              σ_w_sq ^ 2 else 0) =
            (σ_w_sq ^ 2 * (h k' * (h l * if (l : ℤ) = (k' : ℤ) + (i + τ) then 1 else 0))) *
              (∑ k ∈ K, h l' * (h k * if (k : ℤ) = (l' : ℤ) + (i - τ') then 1 else 0)) := by
          intro l _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [hcond1 k l', hcond2 l k']
          by_cases hk : (k : ℤ) = (l' : ℤ) + (i - τ') <;>
            by_cases hl : (l : ℤ) = (k' : ℤ) + (i + τ) <;>
            simp only [hk, hl, and_self, and_false, false_and, ↓reduceIte] <;> ring
        rw [Finset.sum_congr rfl hterm3, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      rw [hprod_in]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    rw [hsum1, hsum2, hsum3]
    ring
  -- Step 2: Show L → ∞ convergence on BOTH sides of `htrunc_eval`!
  -- First, RHS L → ∞ via Tannery (`tendsto_tsum_of_dominated_convergence`)!
  have hhZ_sum : Summable (fun k : ℤ ↦ |filterZ h k|) := summable_abs_filterZ hh
  let Mh : ℝ := ∑' k : ℤ, |filterZ h k|
  have hMh_nn : 0 ≤ Mh := tsum_nonneg fun _ ↦ abs_nonneg _
  have hhZ_le : ∀ m : ℤ, |filterZ h m| ≤ Mh := fun m ↦ hhZ_sum.le_tsum m fun _ _ ↦ abs_nonneg _
  have htend_2 : ∀ d : ℤ, Tendsto (fun L ↦ ∑' k : ℤ, hL L k * hL L (k + d)) atTop
      (𝓝 (∑' k : ℤ, filterZ h k * filterZ h (k + d))) := fun d ↦ by
    refine tendsto_tsum_of_dominated_convergence (hhZ_sum.mul_right Mh)
      (fun k ↦ (hhL_tend k).mul (hhL_tend (k + d))) (Eventually.of_forall fun L k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hhL_abs_le L k) ((hhL_abs_le L (k + d)).trans (hhZ_le (k + d)))
      (abs_nonneg _) (abs_nonneg _)
  have htend_4 : Tendsto
      (fun L ↦ ∑' k : ℤ, hL L k * hL L (k + τ) * hL L (k - i) * hL L (k - i + τ')) atTop
      (𝓝 (∑' k : ℤ,
        filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ'))) := by
    refine tendsto_tsum_of_dominated_convergence (hhZ_sum.mul_right (Mh ^ 3))
      (fun k ↦ (((hhL_tend k).mul (hhL_tend (k + τ))).mul (hhL_tend (k - i))).mul
        (hhL_tend (k - i + τ'))) (Eventually.of_forall fun L k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have b1 := hhL_abs_le L k
    have b2 := (hhL_abs_le L (k + τ)).trans (hhZ_le (k + τ))
    have b3 := (hhL_abs_le L (k - i)).trans (hhZ_le (k - i))
    have b4 := (hhL_abs_le L (k - i + τ')).trans (hhZ_le (k - i + τ'))
    calc
      |hL L k| * |hL L (k + τ)| * |hL L (k - i)| * |hL L (k - i + τ')|
          ≤ |filterZ h k| * Mh * Mh * Mh := by
            have p1 : |hL L k| * |hL L (k + τ)| ≤ |filterZ h k| * Mh :=
              mul_le_mul b1 b2 (abs_nonneg _) (abs_nonneg _)
            have p2 : |hL L k| * |hL L (k + τ)| * |hL L (k - i)| ≤ |filterZ h k| * Mh * Mh :=
              mul_le_mul p1 b3 (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMh_nn)
            exact mul_le_mul p2 b4 (abs_nonneg _) (by positivity)
      _ = |filterZ h k| * Mh ^ 3 := by ring
  have hrhs_tend : Tendsto (fun L ↦
      (ε - 3) * σ_w_sq ^ 2 *
        (∑' k : ℤ, hL L k * hL L (k + τ) * hL L (k - i) * hL L (k - i + τ')) +
      ((σ_w_sq * ∑' k : ℤ, hL L k * hL L (k + i)) *
          (σ_w_sq * ∑' l : ℤ, hL L l * hL L (l + (i + τ - τ'))) +
        (σ_w_sq * ∑' k : ℤ, hL L k * hL L (k + (i + τ))) *
          (σ_w_sq * ∑' l : ℤ, hL L l * hL L (l + (i - τ'))))) atTop
      (𝓝 ((ε - 3) * σ_w_sq ^ 2 *
        (∑' k : ℤ, filterZ h k * filterZ h (k + τ) * filterZ h (k - i) * filterZ h (k - i + τ')) +
      (γ i * γ (i + τ - τ') + γ (i + τ) * γ (i - τ')))) := by
    dsimp only [γ]
    simp_rw [inputAutocovariance_eq_tsum_filterZ hh σ_w_sq]
    exact (htend_4.const_mul _).add
      ((((htend_2 i).const_mul σ_w_sq).mul ((htend_2 (i + τ - τ')).const_mul σ_w_sq)).add
        (((htend_2 (i + τ)).const_mul σ_w_sq).mul ((htend_2 (i - τ')).const_mul σ_w_sq)))
  have hCw4_nn : 0 ≤ ε * σ_w_sq ^ 2 :=
    (integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _).trans_eq (hw_fourth 0)
  have hw_norm4 : ∀ u : ℤ,
      eLpNorm (w u) 4 P ≤ ENNReal.ofReal ((ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ))) := fun u ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hw_mem4 u).aestronglyMeasurable]
    have hpt : ∀ ω : Ω, ‖w u ω‖ₑ ^ ((4 : ℝ≥0∞).toReal) = ENNReal.ofReal ((w u ω) ^ 4) := fun ω ↦ by
      rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow (abs_nonneg _), (by decide : Even 4).pow_abs]
    simp_rw [hpt]
    have hint4 : Integrable (fun ω ↦ (w u ω) ^ 4) P := by
      simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
        (hw_mem4 u).integrable_norm_pow (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hint4
      (ae_of_all _ fun _ ↦ (by decide : Even 4).pow_nonneg _), hw_fourth u,
      ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hCw4_nn (by positivity)]
  let M4 : ℝ≥0∞ := ENNReal.ofReal ((ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ)))
  have hx_mem4 : ∀ u : ℤ, MemLp (x u) 4 P := fun u ↦
    memLp_causalLinearProcess_of_eLpNorm_le (by norm_num) ENNReal.ofReal_ne_top hh
      (fun v ↦ (hw_mem4 v).aestronglyMeasurable) hw_norm4 u
  have hx_tail_tend : ∀ u : ℤ, Tendsto (fun L ↦ ∫ ω, (x u ω - xL L u ω) ^ 4 ∂P) atTop (𝓝 0) := by
    intro u
    let h_rem : ℕ → ℕ → ℝ := fun L k ↦ if k < L then 0 else h k
    have hh_rem : ∀ L : ℕ, Summable (fun k : ℕ ↦ |h_rem L k|) := fun L ↦
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
        by_cases hk : k < L <;> simp [h_rem, hk]) hh
    have hae_u : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ |h k * w (u - (k : ℤ)) ω|) :=
      ae_summable_abs_mul_lag_of_eLpNorm_le (by norm_num) ENNReal.ofReal_ne_top hh
        (fun v ↦ (hw_mem4 v).aestronglyMeasurable) hw_norm4 u
    have hdiff_ae : ∀ L : ℕ,
        (fun ω ↦ x u ω - xL L u ω) =ᵐ[P] causalLinearProcess (h_rem L) w u := by
      intro L
      filter_upwards [hae_u] with ω hω
      have hω' : Summable (fun k : ℕ ↦ h k * w (u - (k : ℤ)) ω) := hω.of_abs
      have hsplit := hω'.sum_add_tsum_nat_add L
      have heq_rem : (∑' j : ℕ, h (j + L) * w (u - ((j + L : ℕ) : ℤ)) ω) =
          causalLinearProcess (h_rem L) w u ω := by
        rw [causalLinearProcess_apply]
        have hs' : Summable (fun k : ℕ ↦ h_rem L k * w (u - (k : ℤ)) ω) :=
          hω.of_norm_bounded (fun k ↦ by
            rw [Real.norm_eq_abs]; by_cases hk : k < L
            · simp only [h_rem, hk, ↓reduceIte, zero_mul, abs_zero]
              exact abs_nonneg _
            · simp [h_rem, hk])
        have hsplit2 := hs'.sum_add_tsum_nat_add L
        have hsum0 : ∑ k ∈ Finset.range L, h_rem L k * w (u - (k : ℤ)) ω = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [h_rem, Finset.mem_range.mp hk]
        rw [hsum0, zero_add] at hsplit2
        rw [← hsplit2]
        refine tsum_congr fun j ↦ ?_
        have hnot : ¬ j + L < L := by omega
        simp [h_rem, hnot]
      have hxL_eq : xL L u ω = ∑ k ∈ Finset.range L, h k * w (u - (k : ℤ)) ω := rfl
      have hx_eq : x u ω = ∑' k : ℕ, h k * w (u - (k : ℤ)) ω := causalLinearProcess_apply h w u ω
      linarith
    have hnorm_le : ∀ L : ℕ, ∫ ω, (x u ω - xL L u ω) ^ 4 ∂P ≤
        ((∑' k : ℕ, |h (k + L)|) * ((ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ)))) ^ 4 := by
      intro L
      have hxL_mem4 : MemLp (xL L u) 4 P := by
        dsimp only [xL]
        induction L with
        | zero => simp
        | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hw_mem4 _).const_mul _)
      have hsub_mem4 : MemLp (fun ω ↦ x u ω - xL L u ω) 4 P := (hx_mem4 u).sub hxL_mem4
      have heLp_rem := eLpNorm_causalLinearProcess_le (h := h_rem L) (ε := w) (μ := P)
        (M := M4) (by norm_num) (hh_rem L) (fun v ↦ (hw_mem4 v).aestronglyMeasurable) hw_norm4 u
      have heLp_eq : eLpNorm (fun ω ↦ x u ω - xL L u ω) 4 P =
          eLpNorm (causalLinearProcess (h_rem L) w u) 4 P := eLpNorm_congr_ae (hdiff_ae L)
      have htsum_eq : (∑' k : ℕ, ENNReal.ofReal |h_rem L k|) =
          ENNReal.ofReal (∑' k : ℕ, |h (k + L)|) := by
        have h_sh : Summable (fun k : ℕ ↦ |h (k + L)|) := hh.comp_injective (add_left_injective L)
        have h_rem_sum : Summable (fun k : ℕ ↦ |h_rem L k|) := hh_rem L
        have hsplit := h_rem_sum.sum_add_tsum_nat_add L
        have h0 : ∑ k ∈ Finset.range L, |h_rem L k| = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [h_rem, Finset.mem_range.mp hk]
        rw [h0, zero_add] at hsplit
        have heq_real : (∑' k : ℕ, |h_rem L k|) = ∑' k : ℕ, |h (k + L)| := by
          rw [← hsplit]
          refine tsum_congr fun k ↦ ?_
          have hnot : ¬ k + L < L := by omega
          simp [h_rem, hnot]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) h_rem_sum, heq_real]
      rw [← heLp_eq, htsum_eq, ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ abs_nonneg _)] at heLp_rem
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hsub_mem4.aestronglyMeasurable, ENNReal.toReal_ofNat] at heLp_rem
      have hpt : ∀ ω : Ω, ‖x u ω - xL L u ω‖ₑ ^ (4 : ℝ) = ENNReal.ofReal ((x u ω - xL L u ω) ^ 4) :=
        fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat,
            ← ENNReal.ofReal_pow (abs_nonneg _), (by decide : Even 4).pow_abs]
      simp_rw [hpt] at heLp_rem
      have hint4 : Integrable (fun ω ↦ (x u ω - xL L u ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          hsub_mem4.integrable_norm_pow (by norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hint4
        (ae_of_all _ fun _ ↦ (by decide : Even 4).pow_nonneg _)] at heLp_rem
      have hint_nn : 0 ≤ ∫ ω, (x u ω - xL L u ω) ^ 4 ∂P :=
        integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _
      rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)] at heLp_rem
      have hC_nn : 0 ≤ (∑' k : ℕ, |h (k + L)|) * (ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ)) :=
        mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      have hle := Real.rpow_le_rpow (by positivity)
        ((ENNReal.ofReal_le_ofReal_iff hC_nn).mp heLp_rem) (by norm_num : (0 : ℝ) ≤ 4)
      rwa [← Real.rpow_mul hint_nn, one_div_mul_cancel (by norm_num), Real.rpow_one,
        Real.rpow_ofNat] at hle
    have hrhs0 : Tendsto (fun L : ℕ ↦
        ((∑' k : ℕ, |h (k + L)|) * ((ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ)))) ^ 4) atTop (𝓝 0) := by
      have h1 := ((tendsto_sum_nat_add (fun k : ℕ ↦ |h k|)).mul_const
        ((ε * σ_w_sq ^ 2) ^ (1 / (4 : ℝ)))).pow 4
      simpa using h1
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ (by decide : Even 4).pow_nonneg _)
      hnorm_le hrhs0
  have hprod_L2 : ∀ u d : ℤ,
      Tendsto (fun L ↦ ∫ ω, (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
    intro u d
    have hxL_mem4 : ∀ L (v : ℤ), MemLp (xL L v) 4 P := fun L v ↦ by
      dsimp only [xL]
      induction L with
      | zero => simp
      | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hw_mem4 _).const_mul _)
    have h4_to_2 : ∀ v : ℤ,
        Tendsto (fun L ↦ ∫ ω, (xL L v ω - x v ω) ^ 4 ∂P) atTop (𝓝 0) := fun v ↦ by
      have heq : (fun L ↦ ∫ ω, (xL L v ω - x v ω) ^ 4 ∂P) =
          fun L ↦ ∫ ω, (x v ω - xL L v ω) ^ 4 ∂P := by
        ext L; congr 1; ext ω; ring
      rw [heq]; exact hx_tail_tend v
    have hnorm4_unif : ∀ L (v : ℤ),
        ∫ ω, (xL L v ω) ^ 4 ∂P ≤
          8 * (∫ ω, (xL L v ω - x v ω) ^ 4 ∂P + ∫ ω, (x v ω) ^ 4 ∂P) := fun L v ↦ by
      have h1 : Integrable (fun ω ↦ (xL L v ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 L v).integrable_norm_pow (by norm_num)
      have h2 : Integrable (fun ω ↦ (xL L v ω - x v ω) ^ 4) P := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          ((hxL_mem4 L v).sub (hx_mem4 v)).integrable_norm_pow (by norm_num)
      have h3 : Integrable (fun ω ↦ (x v ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 v).integrable_norm_pow (by norm_num)
      have hle : ∫ ω, (xL L v ω) ^ 4 ∂P ≤
          ∫ ω, 8 * ((xL L v ω - x v ω) ^ 4 + (x v ω) ^ 4) ∂P := by
        refine integral_mono h1 ((h2.add h3).const_mul 8) fun ω ↦ ?_
        have h1' : (xL L v ω) ^ 2 ≤ 2 * ((xL L v ω - x v ω) ^ 2 + (x v ω) ^ 2) := by
          nlinarith [sq_nonneg ((xL L v ω - x v ω) - x v ω)]
        have h2' : (2 * ((xL L v ω - x v ω) ^ 2 + (x v ω) ^ 2)) ^ 2 ≤
            8 * ((xL L v ω - x v ω) ^ 4 + (x v ω) ^ 4) := by
          nlinarith [sq_nonneg ((xL L v ω - x v ω) ^ 2 - (x v ω) ^ 2)]
        calc
          (xL L v ω) ^ 4 = ((xL L v ω) ^ 2) ^ 2 := by ring
          _ ≤ (2 * ((xL L v ω - x v ω) ^ 2 + (x v ω) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (sq_nonneg _) h1' 2
          _ ≤ 8 * ((xL L v ω - x v ω) ^ 4 + (x v ω) ^ 4) := h2'
      rwa [integral_const_mul, integral_add h2 h3] at hle
    have hcs4 : ∀ {f g : Ω → ℝ}, MemLp f 4 P → MemLp g 4 P →
        ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P ≤
          Real.sqrt (∫ ω, f ω ^ 4 ∂P) * Real.sqrt (∫ ω, g ω ^ 4 ∂P) := fun {f g} hf hg ↦ by
      have hf2 : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
        have haesm : AEStronglyMeasurable (fun ω ↦ f ω ^ 2) P := hf.aestronglyMeasurable.pow 2
        refine (memLp_two_iff_integrable_sq haesm).mpr ?_
        have h1 := hf.integrable_norm_pow (by norm_num)
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs,
          show ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 by intro a; ring] using h1
      have hg2 : MemLp (fun ω ↦ g ω ^ 2) 2 P := by
        have haesm : AEStronglyMeasurable (fun ω ↦ g ω ^ 2) P := hg.aestronglyMeasurable.pow 2
        refine (memLp_two_iff_integrable_sq haesm).mpr ?_
        have h1 := hg.integrable_norm_pow (by norm_num)
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs,
          show ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 by intro a; ring] using h1
      have h1 := norm_integral_le_integral_norm (μ := P) (fun ω ↦ f ω ^ 2 * g ω ^ 2)
      simp_rw [norm_mul] at h1
      have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := P) (p := 2) (q := 2)
        Real.HolderConjugate.two_two (f := fun ω ↦ ‖f ω ^ 2‖) (g := fun ω ↦ ‖g ω ^ 2‖)
        (by simpa using hf2.norm) (by simpa using hg2.norm)
      have hnn : 0 ≤ ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P :=
        integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn] at h1
      have hl : ∫ ω, ‖‖f ω ^ 2‖‖ * ‖‖g ω ^ 2‖‖ ∂P = ∫ ω, ‖f ω ^ 2‖ * ‖g ω ^ 2‖ ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp
      have hp_f : (∫ ω, ‖‖f ω ^ 2‖‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ ω, f ω ^ 4 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp; ring
      have hp_g : (∫ ω, ‖‖g ω ^ 2‖‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp; ring
      rw [hl, hp_f, hp_g] at h2
      exact h1.trans h2
    have hle_L : ∀ L : ℕ, ∫ ω, (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2 ∂P ≤
        2 * Real.sqrt (∫ ω, (xL L u ω - x u ω) ^ 4 ∂P) *
            Real.sqrt (8 * (∫ ω, (xL L (u + d) ω - x (u + d) ω) ^ 4 ∂P +
              ∫ ω, (x (u + d) ω) ^ 4 ∂P)) +
          2 * Real.sqrt (∫ ω, (x u ω) ^ 4 ∂P) *
            Real.sqrt (∫ ω, (xL L (u + d) ω - x (u + d) ω) ^ 4 ∂P) := by
      intro L
      have hm_diff_u : MemLp (fun ω ↦ xL L u ω - x u ω) 4 P := (hxL_mem4 L u).sub (hx_mem4 u)
      have hm_diff_d : MemLp (fun ω ↦ xL L (u + d) ω - x (u + d) ω) 4 P :=
        (hxL_mem4 L (u + d)).sub (hx_mem4 (u + d))
      have hint_lhs : Integrable
          (fun ω ↦ (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2) P := by
        have haesm : AEStronglyMeasurable
            (fun ω ↦ xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) P :=
          (((hxL_mem4 L u).aestronglyMeasurable.mul (hxL_mem4 L (u + d)).aestronglyMeasurable).sub
            ((hx_mem4 u).aestronglyMeasurable.mul (hx_mem4 (u + d)).aestronglyMeasurable))
        have hint_a : Integrable (fun ω ↦ (xL L u ω * xL L (u + d) ω) ^ 2) P := by
          have h4a : Integrable (fun ω ↦ (xL L u ω) ^ 4) P := by
            simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
              (hxL_mem4 L u).integrable_norm_pow (by norm_num)
          have h4b : Integrable (fun ω ↦ (xL L (u + d) ω) ^ 4) P := by
            simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
              (hxL_mem4 L (u + d)).integrable_norm_pow (by norm_num)
          refine (h4a.add h4b).mono'
            (((hxL_mem4 L u).aestronglyMeasurable.mul
              (hxL_mem4 L (u + d)).aestronglyMeasurable).pow 2) (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          dsimp only [Pi.add_apply]
          rw [show (xL L u ω) ^ 4 = ((xL L u ω) ^ 2) ^ 2 by ring,
            show (xL L (u + d) ω) ^ 4 = ((xL L (u + d) ω) ^ 2) ^ 2 by ring]
          nlinarith [sq_nonneg ((xL L u ω) ^ 2 - (xL L (u + d) ω) ^ 2)]
        have hint_b : Integrable (fun ω ↦ (x u ω * x (u + d) ω) ^ 2) P := by
          have h4a : Integrable (fun ω ↦ (x u ω) ^ 4) P := by
            simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
              (hx_mem4 u).integrable_norm_pow (by norm_num)
          have h4b : Integrable (fun ω ↦ (x (u + d) ω) ^ 4) P := by
            simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
              (hx_mem4 (u + d)).integrable_norm_pow (by norm_num)
          refine (h4a.add h4b).mono'
            (((hx_mem4 u).aestronglyMeasurable.mul (hx_mem4 (u + d)).aestronglyMeasurable).pow 2)
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          dsimp only [Pi.add_apply]
          rw [show (x u ω) ^ 4 = ((x u ω) ^ 2) ^ 2 by ring,
            show (x (u + d) ω) ^ 4 = ((x (u + d) ω) ^ 2) ^ 2 by ring]
          nlinarith [sq_nonneg ((x u ω) ^ 2 - (x (u + d) ω) ^ 2)]
        exact (memLp_two_iff_integrable_sq haesm).mp
          (((memLp_two_iff_integrable_sq
            ((hxL_mem4 L u).aestronglyMeasurable.mul
              (hxL_mem4 L (u + d)).aestronglyMeasurable)).mpr hint_a).sub
            ((memLp_two_iff_integrable_sq
              ((hx_mem4 u).aestronglyMeasurable.mul
                (hx_mem4 (u + d)).aestronglyMeasurable)).mpr hint_b))
      have hint_p1 : Integrable (fun ω ↦ (xL L u ω - x u ω) ^ 2 * (xL L (u + d) ω) ^ 2) P := by
        have h4a : Integrable (fun ω ↦ (xL L u ω - x u ω) ^ 4) P := by
          simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
            hm_diff_u.integrable_norm_pow (by norm_num)
        have h4b : Integrable (fun ω ↦ (xL L (u + d) ω) ^ 4) P := by
          simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
            (hxL_mem4 L (u + d)).integrable_norm_pow (by norm_num)
        refine (h4a.add h4b).mono'
          ((hm_diff_u.aestronglyMeasurable.pow 2).mul
            ((hxL_mem4 L (u + d)).aestronglyMeasurable.pow 2)) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        dsimp only [Pi.add_apply]
        rw [show (xL L u ω - x u ω) ^ 4 = ((xL L u ω - x u ω) ^ 2) ^ 2 by ring,
          show (xL L (u + d) ω) ^ 4 = ((xL L (u + d) ω) ^ 2) ^ 2 by ring]
        nlinarith [sq_nonneg ((xL L u ω - x u ω) ^ 2 - (xL L (u + d) ω) ^ 2)]
      have hint_p2 : Integrable (fun ω ↦ (x u ω) ^ 2 * (xL L (u + d) ω - x (u + d) ω) ^ 2) P := by
        have h4a : Integrable (fun ω ↦ (x u ω) ^ 4) P := by
          simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
            (hx_mem4 u).integrable_norm_pow (by norm_num)
        have h4b : Integrable (fun ω ↦ (xL L (u + d) ω - x (u + d) ω) ^ 4) P := by
          simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
            hm_diff_d.integrable_norm_pow (by norm_num)
        refine (h4a.add h4b).mono'
          (((hx_mem4 u).aestronglyMeasurable.pow 2).mul (hm_diff_d.aestronglyMeasurable.pow 2))
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        dsimp only [Pi.add_apply]
        rw [show (x u ω) ^ 4 = ((x u ω) ^ 2) ^ 2 by ring,
          show (xL L (u + d) ω - x (u + d) ω) ^ 4 =
            ((xL L (u + d) ω - x (u + d) ω) ^ 2) ^ 2 by ring]
        nlinarith [sq_nonneg ((x u ω) ^ 2 - (xL L (u + d) ω - x (u + d) ω) ^ 2)]
      have hmono : ∫ ω, (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2 ∂P ≤
          ∫ ω, 2 * ((xL L u ω - x u ω) ^ 2 * (xL L (u + d) ω) ^ 2) +
            2 * ((x u ω) ^ 2 * (xL L (u + d) ω - x (u + d) ω) ^ 2) ∂P := by
        refine integral_mono hint_lhs ((hint_p1.const_mul 2).add (hint_p2.const_mul 2)) fun ω ↦ ?_
        have hdiff_id : xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω =
            (xL L u ω - x u ω) * xL L (u + d) ω + x u ω * (xL L (u + d) ω - x (u + d) ω) := by
          ring
        rw [hdiff_id]
        nlinarith [sq_nonneg ((xL L u ω - x u ω) * xL L (u + d) ω -
          x u ω * (xL L (u + d) ω - x (u + d) ω))]
      rw [integral_add (hint_p1.const_mul 2) (hint_p2.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
      refine hmono.trans (add_le_add ?_ ?_)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hcs4 hm_diff_u (hxL_mem4 L (u + d))).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnorm4_unif L (u + d)))
            (Real.sqrt_nonneg _))) (by norm_num)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcs4 (hx_mem4 u) hm_diff_d) (by norm_num)
    have hrhs_zero : Tendsto (fun L ↦
        2 * Real.sqrt (∫ ω, (xL L u ω - x u ω) ^ 4 ∂P) *
            Real.sqrt (8 * (∫ ω, (xL L (u + d) ω - x (u + d) ω) ^ 4 ∂P +
              ∫ ω, (x (u + d) ω) ^ 4 ∂P)) +
          2 * Real.sqrt (∫ ω, (x u ω) ^ 4 ∂P) *
            Real.sqrt (∫ ω, (xL L (u + d) ω - x (u + d) ω) ^ 4 ∂P)) atTop (𝓝 0) := by
      have hs1 : Tendsto (fun L ↦ Real.sqrt (∫ ω, (xL L u ω - x u ω) ^ 4 ∂P)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp (h4_to_2 u)
      have hs2 : Tendsto
          (fun L ↦ Real.sqrt (8 * (∫ ω, (xL L (u + d) ω - x (u + d) ω) ^ 4 ∂P +
            ∫ ω, (x (u + d) ω) ^ 4 ∂P))) atTop
          (𝓝 (Real.sqrt (8 * (0 + ∫ ω, (x (u + d) ω) ^ 4 ∂P)))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (((h4_to_2 (u + d)).add_const _).const_mul 8)
      have hs3 : Tendsto (fun L ↦ Real.sqrt (∫ ω, (xL L (u + d) ω - x (u + d) ω) ^ 4 ∂P))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp (h4_to_2 (u + d))
      have hsum := ((hs1.const_mul 2).mul hs2).add
        (hs3.const_mul (2 * Real.sqrt (∫ ω, (x u ω) ^ 4 ∂P)))
      simpa using hsum
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle_L hrhs_zero
  have hY_L2 : ∀ (u d : ℤ),
      Tendsto (fun L ↦ ∫ ω,
        ((xL L u ω * xL L (u + d) ω - ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) -
          (x u ω * x (u + d) ω - γ d)) ^ 2 ∂P) atTop (𝓝 0) := by
    intro u d
    have hmean_eq : γ d = ∫ ω', x u ω' * x (u + d) ω' ∂P :=
      (integral_causalLinearProcess_mul_add_eq hw_wn hh u d).symm
    have hmem_L : ∀ L : ℕ, MemLp (fun ω ↦ xL L u ω * xL L (u + d) ω) 2 P := fun L ↦ by
      have hxL_mem4 : ∀ v : ℤ, MemLp (xL L v) 4 P := fun v ↦ by
        dsimp only [xL]
        induction L with
        | zero => simp
        | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hw_mem4 _).const_mul _)
      have h4a : Integrable (fun ω ↦ (xL L u ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 u).integrable_norm_pow (by norm_num)
      have h4b : Integrable (fun ω ↦ (xL L (u + d) ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 (u + d)).integrable_norm_pow (by norm_num)
      have haesm : AEStronglyMeasurable (fun ω ↦ xL L u ω * xL L (u + d) ω) P :=
        (hxL_mem4 u).aestronglyMeasurable.mul (hxL_mem4 (u + d)).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq haesm).mpr ?_
      refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      dsimp only [Pi.add_apply]
      rw [show (xL L u ω) ^ 4 = ((xL L u ω) ^ 2) ^ 2 by ring,
        show (xL L (u + d) ω) ^ 4 = ((xL L (u + d) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((xL L u ω) ^ 2 - (xL L (u + d) ω) ^ 2)]
    have hmem_inf : MemLp (fun ω ↦ x u ω * x (u + d) ω) 2 P := by
      have h4a : Integrable (fun ω ↦ (x u ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 u).integrable_norm_pow (by norm_num)
      have h4b : Integrable (fun ω ↦ (x (u + d) ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 (u + d)).integrable_norm_pow (by norm_num)
      have haesm : AEStronglyMeasurable (fun ω ↦ x u ω * x (u + d) ω) P :=
        (hx_mem4 u).aestronglyMeasurable.mul (hx_mem4 (u + d)).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq haesm).mpr ?_
      refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      dsimp only [Pi.add_apply]
      rw [show (x u ω) ^ 4 = ((x u ω) ^ 2) ^ 2 by ring,
        show (x (u + d) ω) ^ 4 = ((x (u + d) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((x u ω) ^ 2 - (x (u + d) ω) ^ 2)]
    have hmean_tend : Tendsto (fun L ↦ ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) atTop (𝓝 (γ d)) := by
      rw [hmean_eq, tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ L : ℕ, ‖(∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) -
          (∫ ω', x u ω' * x (u + d) ω' ∂P)‖ ≤
          Real.sqrt (∫ ω', (xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω') ^ 2 ∂P) := by
        intro L
        rw [← integral_sub ((hmem_L L).integrable (by norm_num))
          (hmem_inf.integrable (by norm_num))]
        have h1 := norm_integral_le_integral_norm (μ := P)
          (fun ω' ↦ xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω')
        have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := P) (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (f := fun ω' ↦ ‖xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω'‖)
          (g := fun _ ↦ (1 : ℝ)) (by simpa using ((hmem_L L).sub hmem_inf).norm)
          (memLp_const (1 : ℝ))
        have hr1 : (∫ ω', ‖‖xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω'‖‖ ^ (2 : ℝ) ∂P) ^
            (1 / (2 : ℝ)) =
            Real.sqrt (∫ ω', (xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω') ^ 2 ∂P) := by
          rw [Real.sqrt_eq_rpow]; congr 1
          refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_); simp
        have hr2 : (∫ _ω', ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = 1 := by simp [probReal_univ]
        have hl : ∫ ω', ‖‖xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω'‖‖ * ‖(1 : ℝ)‖ ∂P =
            ∫ ω', ‖xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω'‖ ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_); simp
        rw [hl, hr1, hr2, mul_one] at h2
        exact h1.trans h2
      have hs : Tendsto
          (fun L ↦ Real.sqrt (∫ ω', (xL L u ω' * xL L (u + d) ω' - x u ω' * x (u + d) ω') ^ 2 ∂P))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp (hprod_L2 u d)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hs
    have hle_sub : ∀ L : ℕ, ∫ ω,
        ((xL L u ω * xL L (u + d) ω - ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) -
          (x u ω * x (u + d) ω - γ d)) ^ 2 ∂P ≤
        2 * ∫ ω, (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2 ∂P +
          2 * ((∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) - γ d) ^ 2 := fun L ↦ by
      have hint_lhs : Integrable (fun ω ↦
          ((xL L u ω * xL L (u + d) ω - ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) -
            (x u ω * x (u + d) ω - γ d)) ^ 2) P :=
        (((hmem_L L).sub (memLp_const _)).sub (hmem_inf.sub (memLp_const _))).integrable_sq
      have hint_r1 : Integrable
          (fun ω ↦ (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2) P :=
        ((hmem_L L).sub hmem_inf).integrable_sq
      have hle : ∫ ω, ((xL L u ω * xL L (u + d) ω - ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) -
          (x u ω * x (u + d) ω - γ d)) ^ 2 ∂P ≤
          ∫ ω, 2 * (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2 +
            2 * ((∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) - γ d) ^ 2 ∂P := by
        refine integral_mono hint_lhs ((hint_r1.const_mul 2).add (integrable_const _)) fun ω ↦ ?_
        set A := xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω
        set B := (∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) - γ d
        have hsq : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
        have hid : (xL L u ω * xL L (u + d) ω - ∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) -
            (x u ω * x (u + d) ω - γ d) = A - B := by dsimp [A, B]; ring
        rw [hid]; exact hsq
      rwa [integral_add (hint_r1.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    have hrhs0 : Tendsto (fun L ↦
        2 * ∫ ω, (xL L u ω * xL L (u + d) ω - x u ω * x (u + d) ω) ^ 2 ∂P +
          2 * ((∫ ω', xL L u ω' * xL L (u + d) ω' ∂P) - γ d) ^ 2) atTop (𝓝 0) := by
      have h2 := ((hmean_tend.sub_const (γ d)).pow 2).const_mul 2
      simpa using ((hprod_L2 u d).const_mul 2).add h2
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle_sub hrhs0
  have hlhs_tend : Tendsto (fun L ↦ ∫ ω, Y₁L L ω * Y₂L L ω ∂P) atTop (𝓝 (∫ ω, Y₁ ω * Y₂ ω ∂P)) := by
    have hmem_Y₁L : ∀ L : ℕ, MemLp (Y₁L L) 2 P := fun L ↦ by
      have hxL_mem4 : ∀ v : ℤ, MemLp (xL L v) 4 P := fun v ↦ by
        dsimp only [xL]
        induction L with
        | zero => simp
        | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hw_mem4 _).const_mul _)
      have haesm : AEStronglyMeasurable (fun ω ↦ xL L t ω * xL L (t + τ) ω) P :=
        (hxL_mem4 t).aestronglyMeasurable.mul (hxL_mem4 (t + τ)).aestronglyMeasurable
      have h4a : Integrable (fun ω ↦ (xL L t ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 t).integrable_norm_pow (by norm_num)
      have h4b : Integrable (fun ω ↦ (xL L (t + τ) ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 (t + τ)).integrable_norm_pow (by norm_num)
      refine ((memLp_two_iff_integrable_sq haesm).mpr ?_).sub (memLp_const _)
      refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      dsimp only [Pi.add_apply]
      rw [show (xL L t ω) ^ 4 = ((xL L t ω) ^ 2) ^ 2 by ring,
        show (xL L (t + τ) ω) ^ 4 = ((xL L (t + τ) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((xL L t ω) ^ 2 - (xL L (t + τ) ω) ^ 2)]
    have hmem_Y₂L : ∀ L : ℕ, MemLp (Y₂L L) 2 P := fun L ↦ by
      have hxL_mem4 : ∀ v : ℤ, MemLp (xL L v) 4 P := fun v ↦ by
        dsimp only [xL]
        induction L with
        | zero => simp
        | succ L ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((hw_mem4 _).const_mul _)
      have haesm : AEStronglyMeasurable (fun ω ↦ xL L s ω * xL L (s + τ') ω) P :=
        (hxL_mem4 s).aestronglyMeasurable.mul (hxL_mem4 (s + τ')).aestronglyMeasurable
      have h4a : Integrable (fun ω ↦ (xL L s ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 s).integrable_norm_pow (by norm_num)
      have h4b : Integrable (fun ω ↦ (xL L (s + τ') ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hxL_mem4 (s + τ')).integrable_norm_pow (by norm_num)
      refine ((memLp_two_iff_integrable_sq haesm).mpr ?_).sub (memLp_const _)
      refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      dsimp only [Pi.add_apply]
      rw [show (xL L s ω) ^ 4 = ((xL L s ω) ^ 2) ^ 2 by ring,
        show (xL L (s + τ') ω) ^ 4 = ((xL L (s + τ') ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((xL L s ω) ^ 2 - (xL L (s + τ') ω) ^ 2)]
    have hmem_Y₁ : MemLp Y₁ 2 P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ x t ω * x (t + τ) ω) P :=
        (hx_mem4 t).aestronglyMeasurable.mul (hx_mem4 (t + τ)).aestronglyMeasurable
      have h4a : Integrable (fun ω ↦ (x t ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 t).integrable_norm_pow (by norm_num)
      have h4b : Integrable (fun ω ↦ (x (t + τ) ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 (t + τ)).integrable_norm_pow (by norm_num)
      refine ((memLp_two_iff_integrable_sq haesm).mpr ?_).sub (memLp_const _)
      refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      dsimp only [Pi.add_apply]
      rw [show (x t ω) ^ 4 = ((x t ω) ^ 2) ^ 2 by ring,
        show (x (t + τ) ω) ^ 4 = ((x (t + τ) ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((x t ω) ^ 2 - (x (t + τ) ω) ^ 2)]
    have hmem_Y₂ : MemLp Y₂ 2 P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ x s ω * x (s + τ') ω) P :=
        (hx_mem4 s).aestronglyMeasurable.mul (hx_mem4 (s + τ')).aestronglyMeasurable
      have h4a : Integrable (fun ω ↦ (x s ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 s).integrable_norm_pow (by norm_num)
      have h4b : Integrable (fun ω ↦ (x (s + τ') ω) ^ 4) P := by
        simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
          (hx_mem4 (s + τ')).integrable_norm_pow (by norm_num)
      refine ((memLp_two_iff_integrable_sq haesm).mpr ?_).sub (memLp_const _)
      refine (h4a.add h4b).mono' (haesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      dsimp only [Pi.add_apply]
      rw [show (x s ω) ^ 4 = ((x s ω) ^ 2) ^ 2 by ring,
        show (x (s + τ') ω) ^ 4 = ((x (s + τ') ω) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg ((x s ω) ^ 2 - (x (s + τ') ω) ^ 2)]
    have hcs2 : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P →
        ‖∫ ω, f ω * g ω ∂P‖ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
      intro f g hf hg
      have h1 := norm_integral_le_integral_norm (μ := P) (fun ω ↦ f ω * g ω)
      simp_rw [norm_mul] at h1
      have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := P) (p := 2) (q := 2)
        Real.HolderConjugate.two_two (f := fun ω ↦ ‖f ω‖) (g := fun ω ↦ ‖g ω‖)
        (by simpa using hf.norm) (by simpa using hg.norm)
      have hl : ∫ ω, ‖‖f ω‖‖ * ‖‖g ω‖‖ ∂P = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp
      have hp_f : (∫ ω, ‖‖f ω‖‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp
      have hp_g : (∫ ω, ‖‖g ω‖‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp
      rw [hl, hp_f, hp_g] at h2
      exact h1.trans h2
    have ht1 : Tendsto (fun L ↦ ∫ ω, (Y₁L L ω - Y₁ ω) ^ 2 ∂P) atTop (𝓝 0) := hY_L2 t τ
    have ht2 : Tendsto (fun L ↦ ∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P) atTop (𝓝 0) := hY_L2 s τ'
    have hunif2 : ∀ L : ℕ, ∫ ω, (Y₂L L ω) ^ 2 ∂P ≤
        2 * (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P + ∫ ω, (Y₂ ω) ^ 2 ∂P) := fun L ↦ by
      have hle : ∫ ω, (Y₂L L ω) ^ 2 ∂P ≤
          ∫ ω, 2 * ((Y₂L L ω - Y₂ ω) ^ 2 + (Y₂ ω) ^ 2) ∂P := by
        refine integral_mono (hmem_Y₂L L).integrable_sq
          ((((hmem_Y₂L L).sub hmem_Y₂).integrable_sq.add hmem_Y₂.integrable_sq).const_mul 2)
          fun ω ↦ ?_
        nlinarith [sq_nonneg ((Y₂L L ω - Y₂ ω) - Y₂ ω)]
      rw [integral_const_mul] at hle
      have hadd := integral_add (((hmem_Y₂L L).sub hmem_Y₂).integrable_sq) hmem_Y₂.integrable_sq
      have hadd' : (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 + (Y₂ ω) ^ 2 ∂P) =
          (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P) + ∫ ω, (Y₂ ω) ^ 2 ∂P := hadd
      exact hle.trans_eq (by rw [hadd'])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff : ∀ L : ℕ, ‖(∫ ω, Y₁L L ω * Y₂L L ω ∂P) - (∫ ω, Y₁ ω * Y₂ ω ∂P)‖ ≤
        Real.sqrt (∫ ω, (Y₁L L ω - Y₁ ω) ^ 2 ∂P) *
          Real.sqrt (2 * (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P + ∫ ω, (Y₂ ω) ^ 2 ∂P)) +
        Real.sqrt (∫ ω, (Y₁ ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P) := fun L ↦ by
      have hid_int : (∫ ω, Y₁L L ω * Y₂L L ω ∂P) - (∫ ω, Y₁ ω * Y₂ ω ∂P) =
          ∫ ω, Y₁L L ω * Y₂L L ω - Y₁ ω * Y₂ ω ∂P :=
        (integral_sub ((hmem_Y₁L L).integrable_mul (hmem_Y₂L L))
          (hmem_Y₁.integrable_mul hmem_Y₂)).symm
      rw [hid_int]
      have hsp : (fun ω ↦ Y₁L L ω * Y₂L L ω - Y₁ ω * Y₂ ω) =
          fun ω ↦ (Y₁L L ω - Y₁ ω) * Y₂L L ω + Y₁ ω * (Y₂L L ω - Y₂ ω) := by ext ω; ring
      have hadd := integral_add (((hmem_Y₁L L).sub hmem_Y₁).integrable_mul (hmem_Y₂L L))
        (hmem_Y₁.integrable_mul ((hmem_Y₂L L).sub hmem_Y₂))
      rw [hsp, show (∫ ω, (Y₁L L ω - Y₁ ω) * Y₂L L ω + Y₁ ω * (Y₂L L ω - Y₂ ω) ∂P) =
        (∫ ω, (Y₁L L ω - Y₁ ω) * Y₂L L ω ∂P) + ∫ ω, Y₁ ω * (Y₂L L ω - Y₂ ω) ∂P from hadd]
      exact (norm_add_le _ _).trans (add_le_add
        ((hcs2 ((hmem_Y₁L L).sub hmem_Y₁) (hmem_Y₂L L)).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hunif2 L)) (Real.sqrt_nonneg _)))
        (hcs2 hmem_Y₁ ((hmem_Y₂L L).sub hmem_Y₂)))
    have hrhs0 : Tendsto (fun L ↦
        Real.sqrt (∫ ω, (Y₁L L ω - Y₁ ω) ^ 2 ∂P) *
          Real.sqrt (2 * (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P + ∫ ω, (Y₂ ω) ^ 2 ∂P)) +
        Real.sqrt (∫ ω, (Y₁ ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have hs1 : Tendsto (fun L ↦ Real.sqrt (∫ ω, (Y₁L L ω - Y₁ ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp ht1
      have hs2 : Tendsto
          (fun L ↦ Real.sqrt (2 * (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P + ∫ ω, (Y₂ ω) ^ 2 ∂P)))
          atTop (𝓝 (Real.sqrt (2 * (0 + ∫ ω, (Y₂ ω) ^ 2 ∂P)))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp ((ht2.add_const _).const_mul 2)
      have hs3 : Tendsto (fun L ↦ Real.sqrt (∫ ω, (Y₂L L ω - Y₂ ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp ht2
      have hsum := (hs1.mul hs2).add (hs3.const_mul (Real.sqrt (∫ ω, (Y₁ ω) ^ 2 ∂P)))
      simpa using hsum
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff hrhs0
  simp_rw [htrunc_eval] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

end BartlettHelpers

end Papers.arxiv_2112_10319.FIRLeastSquares
