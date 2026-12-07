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

public import Papers.arxiv_2112_10319.FilteredWhiteNoise
public import Papers.arxiv_2112_10319.InputNoiseCoupling

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Truncated Causal Linear-Filter Even-Moment Bounds

This module establishes the finite-tap combinatorial and probabilistic even-moment bounds and
Fatou limit helpers underlying Lemmas B.25 and B.26 of `arXiv:2112.10319v2`.

## Main declarations

- `FIRLeastSquares.integral_even_pow_mono_bound`:
  Lyapunov monotonicity for even integer moments on probability spaces.
- `FIRLeastSquares.integral_sum_Icc_cross_trunc_pow_le`:
  `O(N^m)` bound for `2m`-th moments of finite-tap causal linear-filter cross-sums.
- `FIRLeastSquares.integral_sum_Icc_quad_trunc_pow_le`:
  `O(N^m)` bound for `2m`-th moments of centered finite-tap causal linear-filter quadratic sums.
- `FIRLeastSquares.integral_even_pow_le_of_ae_tendsto`:
  Fatou passage to the limit for even integer moments of almost-everywhere convergent sequences.

## Source correspondence

- Appendix B, Lemma B.25 (`\label{lem:Boundedness of Expectation}`, lines 1893–1939) and
  Lemma B.26 (`\label{lemma:strengthed boundedness of moments}`, lines 1990–2063):
  finite-tap combinatorial pairing and functional-digraph cycle-root counting core.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

private lemma eLpNorm_nat_le_of_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {m : ℕ} (hm : 0 < m) {C : ℝ} (_hC : 0 ≤ C)
    (hf : MemLp f (m : ℝ≥0∞) P) (hint : ∫ ω, (f ω) ^ m ∂P ≤ C) (heven : Even m) :
    eLpNorm f (m : ℝ≥0∞) P ≤ ENNReal.ofReal (C ^ (1 / (m : ℝ))) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  have hpt : ∀ ω : Ω, ‖f ω‖ₑ ^ (m : ℝ) = ENNReal.ofReal ((f ω) ^ m) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_real.le,
      Real.rpow_natCast, heven.pow_abs]
  simp_rw [hpt]
  have hint_m : Integrable (fun ω ↦ (f ω) ^ m) P := by
    have h1 := hf.integrable_norm_rpow hm0 hmtop
    simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
      heven.pow_abs] using h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ ↦ heven.pow_nonneg _)]
  have hint_nn : 0 ≤ ∫ ω, (f ω) ^ m ∂P := integral_nonneg fun _ ↦ heven.pow_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hint_nn hint (by positivity))

private lemma integral_pow_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {m : ℕ} (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f (m : ℝ≥0∞) P) (heven : Even m)
    (hnorm : eLpNorm f (m : ℝ≥0∞) P ≤ ENNReal.ofReal C) :
    ∫ ω, (f ω) ^ m ∂P ≤ C ^ m := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hf.aestronglyMeasurable,
    ENNReal.toReal_natCast] at hnorm
  have hpt : ∀ ω : Ω, ‖f ω‖ₑ ^ (m : ℝ) = ENNReal.ofReal ((f ω) ^ m) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_real.le,
      Real.rpow_natCast, heven.pow_abs]
  simp_rw [hpt] at hnorm
  have hint_m : Integrable (fun ω ↦ (f ω) ^ m) P := by
    have h1 := hf.integrable_norm_rpow hm0 hmtop
    simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
      heven.pow_abs] using h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_m
    (ae_of_all _ fun _ ↦ heven.pow_nonneg _)] at hnorm
  have hint_nn : 0 ≤ ∫ ω, (f ω) ^ m ∂P := integral_nonneg fun _ ↦ heven.pow_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)] at hnorm
  have hpow := Real.rpow_le_rpow (by positivity)
    ((ENNReal.ofReal_le_ofReal_iff hC).mp hnorm) hm_real.le
  rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hm_real.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-- Lyapunov monotonicity bound for even integer moments on a probability space: if `0 < k ≤ m`
are even natural numbers and `𝔼[f^m] ≤ C` with `C ≥ 0`, then `f ∈ L^k` and
`𝔼[f^k] ≤ C^(k / m)`. -/
lemma integral_even_pow_mono_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (heven_k : Even k) (heven_m : Even m) {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f (m : ℝ≥0∞) P) (hint : ∫ ω, (f ω) ^ m ∂P ≤ C) :
    MemLp f (k : ℝ≥0∞) P ∧ ∫ ω, (f ω) ^ k ∂P ≤ C ^ ((k : ℝ) / (m : ℝ)) := by
  have hm : 0 < m := hk.trans_le hkm
  have hfk : MemLp f (k : ℝ≥0∞) P := hf.mono_exponent (Nat.cast_le.mpr hkm)
  refine ⟨hfk, ?_⟩
  have h1 : eLpNorm f (k : ℝ≥0∞) P ≤ eLpNorm f (m : ℝ≥0∞) P :=
    eLpNorm_le_eLpNorm_of_exponent_le (Nat.cast_le.mpr hkm)
  have h2 := h1.trans (eLpNorm_nat_le_of_integral_pow_le hm hC hf hint heven_m)
  have h3 := integral_pow_le_of_eLpNorm_le hk (by positivity) hfk heven_k h2
  refine h3.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
  congr 1
  ring

private lemma integral_prod_fin_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hKpos : 0 < K) {f : Fin K → Ω → ℝ} {C : ℝ}
    (hf_mem : ∀ r : Fin K, MemLp (f r) (K : ℝ≥0∞) P)
    (hf_bdd : ∀ r : Fin K, ∫ ω, (f r ω) ^ K ∂P ≤ C) (hKeven : Even K) :
    |∫ ω, ∏ r : Fin K, f r ω ∂P| ≤ C := by
  have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  have hpt : ∀ ω : Ω, |∏ r : Fin K, f r ω| ≤
      (∑ r : Fin K, (f r ω) ^ K) / (K : ℝ) := fun ω ↦ by
    have hprod_nonneg : ∀ r : Fin K, 0 ≤ (f r ω) ^ K := fun r ↦ hKeven.pow_nonneg _
    have hAMGM := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin K ↦ (K : ℝ)⁻¹) (fun r : Fin K ↦ (f r ω) ^ K)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne' : (K : ℝ) ≠ 0)])
      (fun r _ ↦ hprod_nonneg r)
    have hgm : (∏ r : Fin K, ((f r ω) ^ K) ^ ((K : ℝ)⁻¹)) = ∏ r : Fin K, |f r ω| := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← hKeven.pow_abs (f r ω), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne'), Real.rpow_one]
    have ham : (∑ r : Fin K, (K : ℝ)⁻¹ * (f r ω) ^ K) =
        (∑ r : Fin K, (f r ω) ^ K) / (K : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rw [hgm, ham] at hAMGM
    rwa [Finset.abs_prod]
  have hint_rhs : Integrable (fun ω ↦ (∑ r : Fin K, (f r ω) ^ K) / (K : ℝ)) P := by
    refine (integrable_finsetSum Finset.univ fun r _ ↦ ?_).div_const _
    have h1 := (hf_mem r).integrable_norm_pow (Nat.cast_ne_zero.mpr hKpos.ne')
    simpa only [Real.norm_eq_abs, hKeven.pow_abs] using h1
  have haesm_prod : AEStronglyMeasurable (fun ω ↦ ∏ r : Fin K, f r ω) P :=
    Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (hf_mem r).aestronglyMeasurable
  have hint_prod : Integrable (fun ω ↦ ∏ r : Fin K, f r ω) P :=
    hint_rhs.mono' haesm_prod (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).symm ▸ hpt ω)
  have hnorm := (norm_integral_le_integral_norm _).trans (integral_mono hint_prod.norm hint_rhs hpt)
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  rw [integral_div, integral_finsetSum Finset.univ fun r _ ↦ by
    have h1 := (hf_mem r).integrable_norm_pow (Nat.cast_ne_zero.mpr hKpos.ne')
    simpa only [Real.norm_eq_abs, hKeven.pow_abs] using h1]
  have hsum : ∑ r : Fin K, ∫ ω, (f r ω) ^ K ∂P ≤ (K : ℝ) * C :=
    (Finset.sum_le_sum fun r _ ↦ hf_bdd r).trans (by simp [nsmul_eq_mul])
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg K)).trans_eq
    (mul_div_cancel_left₀ C (Nat.cast_ne_zero.mpr hKpos.ne'))

private lemma integral_prod_eq_zero_of_singleton_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) (K : ℝ≥0∞) P) (idx : Fin K → ℤ)
    (hsingle : ∃ r₀ : Fin K, ∀ r : Fin K, r ≠ r₀ → idx r ≠ idx r₀) :
    ∫ ω, ∏ r : Fin K, x (idx r) ω ∂P = 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hsingle
  let S : Finset ℤ := {idx r₀}
  let T : Finset ℤ := (Finset.univ.erase r₀).image idx
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨r, hr, hreq⟩
    exact hr₀ r (Finset.mem_erase.mp hr).1 hreq
  have hblock := hx_ind.indepFun_finset₀ S T hST (fun t ↦ (hx_mem t).aemeasurable)
  let φ : (S → ℝ) → ℝ := fun g ↦ g ⟨idx r₀, Finset.mem_singleton_self _⟩
  let ψ : (T → ℝ) → ℝ := fun g ↦
    ∏ r ∈ (Finset.univ.erase r₀).attach, g ⟨idx r.1, Finset.mem_image_of_mem idx r.2⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := Finset.measurable_prod _ fun _ _ ↦ measurable_pi_apply _
  have hind := hblock.comp hφ hψ
  have hl : φ ∘ (fun ω (i : S) ↦ x i ω) = x (idx r₀) := rfl
  have hr : ψ ∘ (fun ω (i : T) ↦ x i ω) = fun ω ↦ ∏ r ∈ Finset.univ.erase r₀, x (idx r) ω := by
    ext ω
    simp only [Function.comp_apply, ψ,
      Finset.prod_attach (Finset.univ.erase r₀) (fun r ↦ x (idx r) ω)]
  rw [hl, hr] at hind
  have hprod_eq : (fun ω ↦ ∏ r : Fin K, x (idx r) ω) =
      fun ω ↦ x (idx r₀) ω * ∏ r ∈ Finset.univ.erase r₀, x (idx r) ω := by
    ext ω; exact (Finset.mul_prod_erase Finset.univ (fun r ↦ x (idx r) ω) (Finset.mem_univ r₀)).symm
  have hmem_rest : AEStronglyMeasurable (fun ω ↦ ∏ r ∈ Finset.univ.erase r₀, x (idx r) ω) P :=
    Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (hx_mem (idx r)).aestronglyMeasurable
  rw [hprod_eq, hind.integral_fun_mul_eq_mul_integral (hx_mem (idx r₀)).aestronglyMeasurable
    hmem_rest, hx_mean (idx r₀), zero_mul]

private lemma integral_prod_pairs_eq_zero_of_isolated_block {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P) (idx : Fin (2 * m) → ℤ)
    (hsingle : ∃ r₀ : Fin m,
      ∀ r : Fin (2 * m), r.1 ≠ 2 * r₀.1 → r.1 ≠ 2 * r₀.1 + 1 →
        idx r ≠ idx ⟨2 * r₀.1, by omega⟩ ∧ idx r ≠ idx ⟨2 * r₀.1 + 1, by omega⟩) :
    ∫ ω, ∏ r : Fin m,
      (x (idx ⟨2 * r.1, by omega⟩) ω * x (idx ⟨2 * r.1 + 1, by omega⟩) ω -
        if idx ⟨2 * r.1, by omega⟩ = idx ⟨2 * r.1 + 1, by omega⟩ then
          ∫ ω', (x (idx ⟨2 * r.1, by omega⟩) ω') ^ 2 ∂P else 0) ∂P = 0 := by
  classical
  obtain ⟨r₀, hother⟩ := hsingle
  let i₀ : ℤ := idx ⟨2 * r₀.1, by omega⟩
  let j₀ : ℤ := idx ⟨2 * r₀.1 + 1, by omega⟩
  let S : Finset ℤ := {i₀, j₀}
  let rest : Finset (Fin m) := Finset.univ.erase r₀
  let T : Finset ℤ := rest.biUnion fun r ↦ {idx ⟨2 * r.1, by omega⟩, idx ⟨2 * r.1 + 1, by omega⟩}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
    simp only [T, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, rest] at hzT
    obtain ⟨r, hrr₀, hzr⟩ := hzT
    have h1 : (⟨2 * r.1, by omega⟩ : Fin (2 * m)).1 ≠ 2 * r₀.1 := by
      intro heq; apply hrr₀; exact Fin.ext (by dsimp only at heq; omega)
    have h2 : (⟨2 * r.1, by omega⟩ : Fin (2 * m)).1 ≠ 2 * r₀.1 + 1 := by
      dsimp only; omega
    have h3 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)).1 ≠ 2 * r₀.1 := by
      dsimp only; omega
    have h4 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)).1 ≠ 2 * r₀.1 + 1 := by
      intro heq; apply hrr₀; exact Fin.ext (by dsimp only at heq; omega)
    rcases hzr with rfl | rfl
    · have hpair := hother ⟨2 * r.1, by omega⟩ h1 h2
      rcases hzS with h | h
      · exact hpair.1 (by simpa [i₀] using h)
      · exact hpair.2 (by simpa [j₀] using h)
    · have hpair := hother ⟨2 * r.1 + 1, by omega⟩ h3 h4
      rcases hzS with h | h
      · exact hpair.1 (by simpa [i₀] using h)
      · exact hpair.2 (by simpa [j₀] using h)
  have hblock := hx_ind.indepFun_finset₀ S T hST (fun t ↦ (hx_mem t).aemeasurable)
  let c₀ : ℝ := if i₀ = j₀ then ∫ ω', (x i₀ ω') ^ 2 ∂P else 0
  let φ : (S → ℝ) → ℝ := fun g ↦
    g ⟨i₀, Finset.mem_insert_self _ _⟩ *
      g ⟨j₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ - c₀
  let ψ : (T → ℝ) → ℝ := fun g ↦ ∏ r ∈ rest.attach,
    (g ⟨idx ⟨2 * r.1.1, by omega⟩, Finset.mem_biUnion.mpr ⟨r.1, r.2, Finset.mem_insert_self _ _⟩⟩ *
     g ⟨idx ⟨2 * r.1.1 + 1, by omega⟩,
       Finset.mem_biUnion.mpr ⟨r.1, r.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩ -
      (if idx ⟨2 * r.1.1, by omega⟩ = idx ⟨2 * r.1.1 + 1, by omega⟩ then
        ∫ ω', (x (idx ⟨2 * r.1.1, by omega⟩) ω') ^ 2 ∂P else 0))
  have hφ : Measurable φ :=
    Measurable.sub ((measurable_pi_apply _).mul (measurable_pi_apply _)) measurable_const
  have hψ : Measurable ψ := Finset.measurable_prod _ fun _ _ ↦
    Measurable.sub ((measurable_pi_apply _).mul (measurable_pi_apply _)) measurable_const
  have hind := hblock.comp hφ hψ
  let f₀ : Ω → ℝ := fun ω ↦ x i₀ ω * x j₀ ω - c₀
  let g₀ : Ω → ℝ := fun ω ↦ ∏ r ∈ rest,
    (x (idx ⟨2 * r.1, by omega⟩) ω * x (idx ⟨2 * r.1 + 1, by omega⟩) ω -
      if idx ⟨2 * r.1, by omega⟩ = idx ⟨2 * r.1 + 1, by omega⟩ then
        ∫ ω', (x (idx ⟨2 * r.1, by omega⟩) ω') ^ 2 ∂P else 0)
  have hl : φ ∘ (fun ω (i : S) ↦ x i ω) = f₀ := rfl
  have hr : ψ ∘ (fun ω (i : T) ↦ x i ω) = g₀ := by
    ext ω
    simp only [Function.comp_apply, ψ, g₀]
    exact Finset.prod_attach rest fun r ↦
      (x (idx ⟨2 * r.1, by omega⟩) ω * x (idx ⟨2 * r.1 + 1, by omega⟩) ω -
        if idx ⟨2 * r.1, by omega⟩ = idx ⟨2 * r.1 + 1, by omega⟩ then
          ∫ ω', (x (idx ⟨2 * r.1, by omega⟩) ω') ^ 2 ∂P else 0)
  rw [hl, hr] at hind
  have hf₀_int : ∫ ω, f₀ ω ∂P = 0 := by
    have hm1 : MemLp (x i₀) 2 P :=
      (hx_mem i₀).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * m))
    have hm2 : MemLp (x j₀) 2 P :=
      (hx_mem j₀).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * m))
    have hint_mul : Integrable (fun ω ↦ x i₀ ω * x j₀ ω) P := hm1.integrable_mul hm2
    rw [show f₀ = fun ω ↦ x i₀ ω * x j₀ ω - c₀ from rfl, integral_sub hint_mul (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    by_cases heq : i₀ = j₀
    · simp only [c₀, ite_eq_left_iff.mpr (fun h ↦ absurd heq h), heq]
      rw [show (fun ω ↦ x j₀ ω * x j₀ ω) = fun ω ↦ (x j₀ ω) ^ 2 by ext ω; ring]
      exact sub_self _
    · simp only [c₀, ite_eq_right_iff.mpr (fun h ↦ absurd h heq), sub_zero]
      rw [(hx_ind.indepFun heq).integral_fun_mul_eq_mul_integral hm1.aestronglyMeasurable
        hm2.aestronglyMeasurable, hx_mean i₀, zero_mul]
  have hprod_eq : (fun ω ↦ ∏ r : Fin m,
      (x (idx ⟨2 * r.1, by omega⟩) ω * x (idx ⟨2 * r.1 + 1, by omega⟩) ω -
        if idx ⟨2 * r.1, by omega⟩ = idx ⟨2 * r.1 + 1, by omega⟩ then
          ∫ ω', (x (idx ⟨2 * r.1, by omega⟩) ω') ^ 2 ∂P else 0)) =
      fun ω ↦ f₀ ω * g₀ ω := by
    ext ω
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)).symm
  have hf₀_meas : AEStronglyMeasurable f₀ P :=
    ((hx_mem i₀).aestronglyMeasurable.mul (hx_mem j₀).aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hg₀_meas : AEStronglyMeasurable g₀ P :=
    Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦
      (((hx_mem _).aestronglyMeasurable.mul (hx_mem _).aestronglyMeasurable).sub
        aestronglyMeasurable_const)
  rw [hprod_eq, hind.integral_fun_mul_eq_mul_integral hf₀_meas hg₀_meas, hf₀_int, zero_mul]

private lemma card_noSingleton_pi_le {m : ℕ} (hm : 0 < m) (S : Finset ℤ) :
    ((Fintype.piFinset (fun _ : Fin (2 * m) ↦ S)).filter
      (fun idx : Fin (2 * m) → ℤ ↦
        ∀ r : Fin (2 * m), ∃ s : Fin (2 * m), s ≠ r ∧ idx s = idx r)).card ≤
      (2 * m) ^ (2 * m) * S.card ^ m := by
  classical
  let paired : Finset (Fin (2 * m) → ℤ) :=
    (Fintype.piFinset (fun _ : Fin (2 * m) ↦ S)).filter
      (fun idx : Fin (2 * m) → ℤ ↦
        ∀ r : Fin (2 * m), ∃ s : Fin (2 * m), s ≠ r ∧ idx s = idx r)
  by_cases hS : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    have hpe : paired = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun idx hidx ↦ ?_
      have hmem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hidx).1) ⟨0, by omega⟩
      rw [hSe] at hmem
      exact Finset.notMem_empty _ hmem
    change paired.card ≤ _
    rw [hpe, Finset.card_empty]
    exact Nat.zero_le _
  · have hstep : ∀ idx ∈ paired, ∃ (k : ℕ) (_hk : k ≤ m)
        (g : Fin (2 * m) → Fin k) (val : Fin k → ℤ),
        (∀ a : Fin k, val a ∈ S) ∧ (∀ r : Fin (2 * m), idx r = val (g r)) := by
      intro idx hidx
      obtain ⟨hmem, hpair⟩ := Finset.mem_filter.mp hidx
      let im : Finset ℤ := Finset.univ.image idx
      have him_sub : im ⊆ S := by
        intro z hz
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        exact Fintype.mem_piFinset.mp hmem r
      have hfib_ge2 : ∀ z ∈ im, 2 ≤ (Finset.univ.filter fun r : Fin (2 * m) ↦ idx r = z).card := by
        intro z hz
        obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨s₀, hne, heq⟩ := hpair r₀
        have hsub : ({r₀, s₀} : Finset (Fin (2 * m))) ⊆
            Finset.univ.filter fun r : Fin (2 * m) ↦ idx r = idx r₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rcases hx with rfl | rfl <;> [rfl; exact heq]
        have hcard2 : ({r₀, s₀} : Finset (Fin (2 * m))).card = 2 :=
          Finset.card_pair hne.symm
        calc
          2 = ({r₀, s₀} : Finset (Fin (2 * m))).card := hcard2.symm
          _ ≤ (Finset.univ.filter fun r : Fin (2 * m) ↦ idx r = idx r₀).card :=
                Finset.card_le_card hsub
      have hsum_fib : (Finset.univ : Finset (Fin (2 * m))).card =
          ∑ z ∈ im, (Finset.univ.filter fun r : Fin (2 * m) ↦ idx r = z).card := by
        simpa only [Finset.card_univ] using
          Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ) (t := im)
            fun r _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ r)
      have him_le : 2 * im.card ≤ 2 * m := by
        calc
          2 * im.card = ∑ _z ∈ im, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ z ∈ im, (Finset.univ.filter fun r : Fin (2 * m) ↦ idx r = z).card :=
                Finset.sum_le_sum hfib_ge2
          _ = 2 * m := by simpa [Finset.card_univ] using hsum_fib.symm
      have him_le_m : im.card ≤ m := by omega
      let e := im.equivFin
      refine ⟨im.card, him_le_m, fun r ↦ e ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩,
        fun a ↦ (e.symm a).1, fun a ↦ him_sub (e.symm a).2, fun r ↦ ?_⟩
      simp
    have hcard_le : paired.card ≤ ∑ k ∈ Finset.range (m + 1),
        ((Fintype.piFinset (fun _ : Fin (2 * m) ↦ (Finset.univ : Finset (Fin k)))).card *
         (Fintype.piFinset (fun _ : Fin k ↦ S)).card) := by
      let B : Finset (Σ k : ℕ, (Fin (2 * m) → Fin k) × (Fin k → ℤ)) :=
        (Finset.range (m + 1)).sigma fun k ↦
          (Fintype.piFinset (fun _ : Fin (2 * m) ↦ (Finset.univ : Finset (Fin k)))) ×ˢ
          (Fintype.piFinset (fun _ : Fin k ↦ S))
      let ψ : (Σ k : ℕ, (Fin (2 * m) → Fin k) × (Fin k → ℤ)) → (Fin (2 * m) → ℤ) :=
        fun p r ↦ p.2.2 (p.2.1 r)
      have hsub : paired ⊆ B.image ψ := by
        intro idx hidx
        obtain ⟨k, hk, g, val, hval, hcomp⟩ := hstep idx hidx
        refine Finset.mem_image.mpr ⟨⟨k, (g, val)⟩, ?_, funext fun r ↦ (hcomp r).symm⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
          Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _,
            Fintype.mem_piFinset.mpr hval⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
      simp [B, Finset.card_sigma, Finset.card_product]
    have hS_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hS
    have hterm_le : ∀ k ∈ Finset.range (m + 1),
        ((Fintype.piFinset (fun _ : Fin (2 * m) ↦ (Finset.univ : Finset (Fin k)))).card *
         (Fintype.piFinset (fun _ : Fin k ↦ S)).card) ≤
          m ^ (2 * m) * S.card ^ m := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (Nat.pow_le_pow_left hkm _) (Nat.pow_le_pow_right hS_pos hkm)
        (Nat.zero_le _) (Nat.zero_le _)
    refine hcard_le.trans ((Finset.sum_le_sum hterm_le).trans ?_)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hm1 : m + 1 ≤ 2 * m := by omega
    have hexp : m ≤ 2 ^ (2 * m - 1) := by
      clear hterm_le hcard_le hstep
      induction m with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · norm_num
        · have hle : k + 1 + 1 ≤ 2 * (k + 1) := by omega
          have ih' := ih (by omega) hle
          calc
            k + 1 + 1 ≤ 2 * (k + 1) := hle
            _ ≤ 2 * 2 ^ (2 * (k + 1) - 1) := Nat.mul_le_mul_left 2 ih'
            _ ≤ 2 ^ 2 * 2 ^ (2 * (k + 1) - 1) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 ^ (2 * (k + 2) - 1) := by rw [← pow_add]; congr 1; omega
    have hpow : (m + 1) * m ^ (2 * m) ≤ (2 * m) ^ (2 * m) := by
      have h1 : m ^ (2 * m) = m * m ^ (2 * m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      have h2 : (2 * m) ^ (2 * m - 1) = 2 ^ (2 * m - 1) * m ^ (2 * m - 1) := by rw [mul_pow]
      have h3 : m ^ (2 * m) ≤ (2 * m) ^ (2 * m - 1) := by
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ hexp
      calc
        (m + 1) * m ^ (2 * m) ≤ (2 * m) * m ^ (2 * m) := Nat.mul_le_mul_right _ hm1
        _ ≤ (2 * m) * (2 * m) ^ (2 * m - 1) := Nat.mul_le_mul_left _ h3
        _ = (2 * m) ^ (2 * m) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    calc
      (m + 1) * (m ^ (2 * m) * S.card ^ m) = ((m + 1) * m ^ (2 * m)) * S.card ^ m := by ring
      _ ≤ (2 * m) ^ (2 * m) * S.card ^ m := Nat.mul_le_mul_right _ hpow

/-- Finite-tap `2m`-th moment bound for causal linear-filter cross-sums over `Icc (M+1) (M+N)`. -/
lemma integral_sum_Icc_cross_trunc_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {x w : ℤ → Ω → ℝ}
    (hw_ind : iIndepFun w P)
    (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P)
    (hw_mem : ∀ t : ℤ, MemLp (w t) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Cx Cw : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ (2 * m) ∂P ≤ Cx)
    (hCw : ∀ t : ℤ, ∫ ω, (w t ω) ^ (2 * m) ∂P ≤ Cw)
    (M : ℤ) (N L : ℕ)
    (hind_xw : IndepFun (fun ω (i : Set.Icc (M + 1 - (L : ℤ)) (M + (N : ℤ))) ↦ x i ω)
      (fun ω (j : Set.Icc (M + 1) (M + (N : ℤ))) ↦ w j ω) P)
    (α : ℕ → ℝ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) * w t ω) ^ (2 * m) ∂P ≤
      ((2 * m) ^ (2 * m) * (∑ k ∈ Finset.range L, |α k|) ^ (2 * m) * Cx * Cw) * (N : ℝ) ^ m := by
  classical
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  let K : Finset ℕ := Finset.range L
  have hCx_nn : 0 ≤ Cx := (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _).trans (hCx 0)
  have hCw_nn : 0 ≤ Cw := (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _).trans (hCw 0)
  have hTcard : T.card = N := by
    simp only [T, Int.card_Icc]
    omega
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ T, (∑ k ∈ K, α k * x (t - (k : ℤ)) ω) * w t ω
  have hS_eq : ∀ ω : Ω, S ω = ∑ t ∈ T, ∑ k ∈ K, α k * (x (t - (k : ℤ)) ω * w t ω) := fun ω ↦ by
    dsimp only [S]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let I : Finset (ℤ × ℕ) := T ×ˢ K
  have hS_I : ∀ ω : Ω, S ω = ∑ p ∈ I, α p.2 * (x (p.1 - (p.2 : ℤ)) ω * w p.1 ω) := fun ω ↦ by
    rw [hS_eq ω]
    exact (Finset.sum_product (s := T) (t := K)
      (f := fun p : ℤ × ℕ ↦ α p.2 * (x (p.1 - (p.2 : ℤ)) ω * w p.1 ω))).symm
  let J : Finset (Fin (2 * m) → ℤ × ℕ) := Fintype.piFinset (fun _ : Fin (2 * m) ↦ I)
  have hS_pow : ∀ ω : Ω, (S ω) ^ (2 * m) = ∑ idx ∈ J,
      (∏ r : Fin (2 * m), α (idx r).2) *
        ((∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω) *
          (∏ r : Fin (2 * m), w (idx r).1 ω)) := fun ω ↦ by
    rw [hS_I ω, Finset.sum_pow']
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hmem_I : ∀ idx ∈ J, ∀ r : Fin (2 * m), idx r ∈ I := fun idx hidx r ↦
    Fintype.mem_piFinset.mp hidx r
  have hbound_prod : ∀ {f : Fin (2 * m) → Ω → ℝ} {C : ℝ},
      (∀ r, MemLp (f r) ((2 * m : ℕ) : ℝ≥0∞) P) →
      (∀ r, ∫ ω, (f r ω) ^ (2 * m) ∂P ≤ C) →
      Integrable (fun ω ↦ ∏ r : Fin (2 * m), f r ω) P ∧
        |∫ ω, ∏ r : Fin (2 * m), f r ω ∂P| ≤ C := by
    intro f C hf_mem hf_bdd
    have hKpos : 0 < 2 * m := by omega
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
    have hpt : ∀ ω : Ω, |∏ r : Fin (2 * m), f r ω| ≤
        (∑ r : Fin (2 * m), (f r ω) ^ (2 * m)) / (2 * m : ℝ) := fun ω ↦ by
      have hw_sum : ∑ _r : Fin (2 * m), ((2 * m : ℕ) : ℝ)⁻¹ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ h2m_ne
      have hAMGM := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin (2 * m) ↦ ((2 * m : ℕ) : ℝ)⁻¹) (fun r : Fin (2 * m) ↦ (f r ω) ^ (2 * m))
        (fun _ _ ↦ by positivity) hw_sum (fun r _ ↦ (even_two_mul m).pow_nonneg _)
      have hgm : (∏ r : Fin (2 * m), ((f r ω) ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹)) =
          ∏ r : Fin (2 * m), |f r ω| := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← (even_two_mul m).pow_abs (f r ω), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne'), Real.rpow_one]
      have ham : (∑ r : Fin (2 * m), ((2 * m : ℕ) : ℝ)⁻¹ * (f r ω) ^ (2 * m)) =
          (∑ r : Fin (2 * m), (f r ω) ^ (2 * m)) / ((2 * m : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, inv_mul_eq_div]
      rw [hgm, ham] at hAMGM
      push_cast at hAMGM
      rwa [Finset.abs_prod]
    have hint_rhs :
        Integrable (fun ω ↦ (∑ r : Fin (2 * m), (f r ω) ^ (2 * m)) / (2 * m : ℝ)) P := by
      refine (integrable_finsetSum Finset.univ fun r _ ↦ ?_).div_const _
      have h1 := (hf_mem r).integrable_norm_pow (Nat.cast_ne_zero.mpr hKpos.ne')
      simpa only [Real.norm_eq_abs, (even_two_mul m).pow_abs] using h1
    have haesm_prod : AEStronglyMeasurable (fun ω ↦ ∏ r : Fin (2 * m), f r ω) P :=
      Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (hf_mem r).aestronglyMeasurable
    have hint_prod : Integrable (fun ω ↦ ∏ r : Fin (2 * m), f r ω) P :=
      hint_rhs.mono' haesm_prod (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).symm ▸ hpt ω)
    exact ⟨hint_prod, integral_prod_fin_pow_le hKpos hf_mem hf_bdd (even_two_mul m)⟩
  have hind_prod : ∀ idx ∈ J,
      IndepFun (fun ω ↦ ∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω)
        (fun ω ↦ ∏ r : Fin (2 * m), w (idx r).1 ω) P := by
    intro idx hidx
    have hix_mem : ∀ r : Fin (2 * m),
        (idx r).1 - ((idx r).2 : ℤ) ∈ Set.Icc (M + 1 - (L : ℤ)) (M + (N : ℤ)) := fun r ↦ by
      have hp := Finset.mem_product.mp (hmem_I idx hidx r)
      have hp1 := Finset.mem_Icc.mp hp.1
      have hp2 := Finset.mem_range.mp hp.2
      exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
    have hiw_mem : ∀ r : Fin (2 * m), (idx r).1 ∈ Set.Icc (M + 1) (M + (N : ℤ)) := fun r ↦ by
      have hp := Finset.mem_product.mp (hmem_I idx hidx r)
      exact Finset.mem_Icc.mp hp.1
    let φ : (Set.Icc (M + 1 - (L : ℤ)) (M + (N : ℤ)) → ℝ) → ℝ := fun f ↦
      ∏ r : Fin (2 * m), f ⟨(idx r).1 - ((idx r).2 : ℤ), hix_mem r⟩
    let ψ : (Set.Icc (M + 1) (M + (N : ℤ)) → ℝ) → ℝ := fun g ↦
      ∏ r : Fin (2 * m), g ⟨(idx r).1, hiw_mem r⟩
    have hφ : Measurable φ := Finset.measurable_prod _ fun _ _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ := Finset.measurable_prod _ fun _ _ ↦ measurable_pi_apply _
    exact hind_xw.comp hφ hψ
  have hint_term : ∀ idx ∈ J, Integrable (fun ω ↦
      (∏ r : Fin (2 * m), α (idx r).2) *
        ((∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω) *
          (∏ r : Fin (2 * m), w (idx r).1 ω))) P := fun idx hidx ↦ by
    have h1 := (hbound_prod (fun r ↦ hx_mem ((idx r).1 - ((idx r).2 : ℤ)))
      (fun r ↦ hCx _)).1
    have h2 := (hbound_prod (fun r ↦ hw_mem (idx r).1) (fun r ↦ hCw _)).1
    exact ((hind_prod idx hidx).integrable_mul h1 h2).const_mul _
  have h_eval_idx : ∀ idx ∈ J,
      ∫ ω, (∏ r : Fin (2 * m), α (idx r).2) *
          ((∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω) *
            (∏ r : Fin (2 * m), w (idx r).1 ω)) ∂P =
        (∏ r : Fin (2 * m), α (idx r).2) *
          ((∫ ω, ∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω ∂P) *
            (∫ ω, ∏ r : Fin (2 * m), w (idx r).1 ω ∂P)) := fun idx hidx ↦ by
    rw [integral_const_mul]
    congr 1
    exact (hind_prod idx hidx).integral_fun_mul_eq_mul_integral
      (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (hx_mem _).aestronglyMeasurable)
      (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (hw_mem _).aestronglyMeasurable)
  have hS_int : ∫ ω, (S ω) ^ (2 * m) ∂P = ∑ idx ∈ J,
      (∏ r : Fin (2 * m), α (idx r).2) *
        ((∫ ω, ∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω ∂P) *
          (∫ ω, ∏ r : Fin (2 * m), w (idx r).1 ω ∂P)) := by
    simp_rw [hS_pow]
    rw [integral_finsetSum J hint_term]
    exact Finset.sum_congr rfl h_eval_idx
  rw [show (fun ω ↦ (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      (∑ k ∈ Finset.range L, α k * x (t - (k : ℤ)) ω) * w t ω) ^ (2 * m)) =
      fun ω ↦ (S ω) ^ (2 * m) from rfl, hS_int]
  let pairedT : Finset (Fin (2 * m) → ℤ) :=
    (Fintype.piFinset (fun _ : Fin (2 * m) ↦ T)).filter
      (fun t_idx : Fin (2 * m) → ℤ ↦
        ∀ r : Fin (2 * m), ∃ s : Fin (2 * m), s ≠ r ∧ t_idx s = t_idx r)
  let pairedK : Finset (Fin (2 * m) → ℕ) := Fintype.piFinset (fun _ : Fin (2 * m) ↦ K)
  have hterm_le : ∀ idx ∈ J,
      (∏ r : Fin (2 * m), α (idx r).2) *
          ((∫ ω, ∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω ∂P) *
            (∫ ω, ∏ r : Fin (2 * m), w (idx r).1 ω ∂P)) ≤
        if (fun r ↦ (idx r).1) ∈ pairedT then
          (∏ r : Fin (2 * m), |α (idx r).2|) * (Cx * Cw) else 0 := by
    intro idx hidx
    by_cases hpair : (fun r ↦ (idx r).1) ∈ pairedT
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpair h]
      have hx_b := (hbound_prod (fun r ↦ hx_mem ((idx r).1 - ((idx r).2 : ℤ)))
        (fun r ↦ hCx _)).2
      have hw_b := (hbound_prod (fun r ↦ hw_mem (idx r).1) (fun r ↦ hCw _)).2
      have hprod_le : |(∏ r : Fin (2 * m), α (idx r).2) *
          ((∫ ω, ∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω ∂P) *
            (∫ ω, ∏ r : Fin (2 * m), w (idx r).1 ω ∂P))| ≤
          (∏ r : Fin (2 * m), |α (idx r).2|) * (Cx * Cw) := by
        rw [abs_mul, abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hx_b hw_b (abs_nonneg _) hCx_nn)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      exact (le_abs_self _).trans hprod_le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpair]
      have hTmem : (fun r ↦ (idx r).1) ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ T) :=
        Fintype.mem_piFinset.mpr fun r ↦ (Finset.mem_product.mp (hmem_I idx hidx r)).1
      have hsingle : ∃ r₀ : Fin (2 * m), ∀ s : Fin (2 * m), s ≠ r₀ → (idx s).1 ≠ (idx r₀).1 := by
        by_contra hall
        push Not at hall
        exact hpair (Finset.mem_filter.mpr ⟨hTmem, hall⟩)
      have hw0 : ∫ ω, ∏ r : Fin (2 * m), w (idx r).1 ω ∂P = 0 :=
        integral_prod_eq_zero_of_singleton_mem hw_ind hw_mean hw_mem (fun r ↦ (idx r).1) hsingle
      rw [hw0, mul_zero, mul_zero]
  have hsum_le : ∑ idx ∈ J,
      (∏ r : Fin (2 * m), α (idx r).2) *
        ((∫ ω, ∏ r : Fin (2 * m), x ((idx r).1 - ((idx r).2 : ℤ)) ω ∂P) *
          (∫ ω, ∏ r : Fin (2 * m), w (idx r).1 ω ∂P)) ≤
      ∑ idx ∈ J, (if (fun r ↦ (idx r).1) ∈ pairedT then
        (∏ r : Fin (2 * m), |α (idx r).2|) * (Cx * Cw) else 0) :=
    Finset.sum_le_sum hterm_le
  refine hsum_le.trans ?_
  let Jgood : Finset (Fin (2 * m) → ℤ × ℕ) := J.filter fun idx ↦ (fun r ↦ (idx r).1) ∈ pairedT
  have hfilt_sum : ∑ idx ∈ J, (if (fun r ↦ (idx r).1) ∈ pairedT then
        (∏ r : Fin (2 * m), |α (idx r).2|) * (Cx * Cw) else 0) =
      ∑ idx ∈ Jgood, (∏ r : Fin (2 * m), |α (idx r).2|) * (Cx * Cw) := by
    rw [Finset.sum_filter]
  rw [hfilt_sum]
  have hbij : ∑ idx ∈ Jgood, (∏ r : Fin (2 * m), |α (idx r).2|) * (Cx * Cw) =
      ∑ p ∈ pairedT ×ˢ pairedK, (∏ r : Fin (2 * m), |α (p.2 r)|) * (Cx * Cw) := by
    refine Finset.sum_bij (fun idx _ ↦ (fun r ↦ (idx r).1, fun r ↦ (idx r).2))
      (fun idx hidx ↦ ?_)
      (fun a _ b _ hab ↦ funext fun r ↦ Prod.ext (congrFun (congrArg Prod.fst hab) r)
        (congrFun (congrArg Prod.snd hab) r))
      (fun p hp ↦ ⟨fun r ↦ (p.1 r, p.2 r), ?_, rfl⟩)
      (fun _ _ ↦ rfl)
    · have hp := Finset.mem_filter.mp hidx
      exact Finset.mem_product.mpr ⟨hp.2, Fintype.mem_piFinset.mpr fun r ↦
        (Finset.mem_product.mp (hmem_I idx hp.1 r)).2⟩
    · have hp := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp.1).1 r,
         Fintype.mem_piFinset.mp hp.2 r⟩, hp.1⟩
  rw [hbij, show ∑ p ∈ pairedT ×ˢ pairedK, (∏ r : Fin (2 * m), |α (p.2 r)|) * (Cx * Cw) =
    ∑ _t ∈ pairedT, ∑ k ∈ pairedK, (∏ r : Fin (2 * m), |α (k r)|) * (Cx * Cw) from
    Finset.sum_product' pairedT pairedK (fun _t k ↦ (∏ r : Fin (2 * m), |α (k r)|) * (Cx * Cw)),
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have hα_pow : ∑ k ∈ pairedK, ∏ r : Fin (2 * m), |α (k r)| = (∑ k ∈ K, |α k|) ^ (2 * m) := by
    rw [Finset.sum_pow']
  rw [hα_pow]
  have hcard_T : (pairedT.card : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (2 * m) * (N : ℝ) ^ m := by
    exact_mod_cast (card_noSingleton_pi_le hm T).trans_eq (by rw [hTcard])
  have hα_nn : 0 ≤ (∑ k ∈ K, |α k|) ^ (2 * m) :=
    pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _
  calc
    (pairedT.card : ℝ) * ((∑ k ∈ K, |α k|) ^ (2 * m) * (Cx * Cw))
        ≤ (((2 * m : ℕ) : ℝ) ^ (2 * m) * (N : ℝ) ^ m) * ((∑ k ∈ K, |α k|) ^ (2 * m) * (Cx * Cw)) :=
          mul_le_mul_of_nonneg_right hcard_T (mul_nonneg hα_nn (mul_nonneg hCx_nn hCw_nn))
    _ = ((2 * m) ^ (2 * m) * (∑ k ∈ Finset.range L, |α k|) ^ (2 * m) * Cx * Cw) * (N : ℝ) ^ m := by
          push_cast; ring

/-- Finite-tap `2m`-th moment bound for centered causal linear-filter quadratic sums over
`Icc (M+1) (M+N)`. -/
lemma integral_sum_Icc_quad_trunc_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {x : ℤ → Ω → ℝ}
    (hx_ind : iIndepFun x P) (hx_mean : ∀ t : ℤ, ∫ ω, x t ω ∂P = 0)
    (hx_mem : ∀ t : ℤ, MemLp (x t) ((4 * m : ℕ) : ℝ≥0∞) P)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, (x t ω) ^ (4 * m) ∂P ≤ Cx)
    (M : ℤ) (N L : ℕ) (τ₁ τ₂ : ℤ) (α : ℕ → ℝ) :
    ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ (2 * m) ∂P ≤
      ((8 * m) ^ (4 * m) * (∑ k ∈ Finset.range L, |α k|) ^ (4 * m) * Cx) * (N : ℝ) ^ m := by
  classical
  let T : Finset ℤ := Finset.Icc (M + 1) (M + (N : ℤ))
  let K : Finset ℕ := Finset.range L
  have h4m_pos : 0 < 4 * m := by omega
  have h2m_pos : 0 < 2 * m := by omega
  have hCx_nn : 0 ≤ Cx := by
    have hev4 : Even (4 * m) := ⟨2 * m, by ring⟩
    exact (integral_nonneg fun _ ↦ hev4.pow_nonneg _).trans (hCx 0)
  have hx_mem2 : ∀ t : ℤ, MemLp (x t) 2 P := fun t ↦
    (hx_mem t).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 4 * m))
  have hx_mem2m : ∀ t : ℤ, MemLp (x t) ((2 * m : ℕ) : ℝ≥0∞) P := fun t ↦
    (hx_mem t).mono_exponent (by exact_mod_cast (by omega : 2 * m ≤ 4 * m))
  have hTcard : T.card = N := by
    simp only [T, Int.card_Icc]
    omega
  have hmean_prod : ∀ (t : ℤ) (k l : ℕ),
      ∫ ω', x (t - τ₁ - (k : ℤ)) ω' * x (t - τ₂ - (l : ℤ)) ω' ∂P =
        if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
          ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0 := fun t k l ↦ by
    by_cases heq : t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), heq]
      congr 1; ext ω'; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      rw [(hx_ind.indepFun heq).integral_fun_mul_eq_mul_integral
        (hx_mem2 _).aestronglyMeasurable (hx_mem2 _).aestronglyMeasurable, hx_mean _, zero_mul]
  let β : ℤ → ℕ → ℕ → Ω → ℝ := fun t k l ω ↦
    x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω -
      if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
        ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0
  have hS_term : ∀ t ∈ T, ∀ ω : Ω,
      ((∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P) =
        ∑ k ∈ K, ∑ l ∈ K, (α k * α l) * β t k l ω := by
    intro t _ ω
    have hprod_sum : ∀ ω' : Ω,
        (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') * (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') =
          ∑ k ∈ K, ∑ l ∈ K, (α k * α l) * (x (t - τ₁ - (k : ℤ)) ω' * x (t - τ₂ - (l : ℤ)) ω') :=
      fun ω' ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_kl : ∀ k ∈ K, ∀ l ∈ K, Integrable (fun ω' ↦
        (α k * α l) * (x (t - τ₁ - (k : ℤ)) ω' * x (t - τ₂ - (l : ℤ)) ω')) P :=
      fun k _ l _ ↦ (((hx_mem2 _).integrable_mul (hx_mem2 _)).const_mul _)
    have hint_exp :
        ∫ ω', (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P =
          ∑ k ∈ K, ∑ l ∈ K, (α k * α l) *
            (if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
              ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0) := by
      simp_rw [hprod_sum]
      rw [integral_finsetSum K fun k hk ↦ integrable_finsetSum K fun l hl ↦ hint_kl k hk l hl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_finsetSum K fun l hl ↦ hint_kl k hk l hl]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, hmean_prod]
    rw [hprod_sum ω, hint_exp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [β]
    ring
  let I : Finset (ℤ × (ℕ × ℕ)) := T ×ˢ (K ×ˢ K)
  let S : Ω → ℝ := fun ω ↦ ∑ p ∈ I, (α p.2.1 * α p.2.2) * β p.1 p.2.1 p.2.2 ω
  have hS_eq : ∀ ω : Ω, (∑ t ∈ T,
      ((∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ K, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ K, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) = S ω := fun ω ↦ by
    rw [Finset.sum_congr rfl fun t ht ↦ hS_term t ht ω]
    dsimp only [S, I]
    rw [Finset.sum_product' T (K ×ˢ K) (fun t kl ↦ (α kl.1 * α kl.2) * β t kl.1 kl.2 ω)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (Finset.sum_product' K K (fun k l ↦ (α k * α l) * β t k l ω)).symm
  let J : Finset (Fin (2 * m) → ℤ × (ℕ × ℕ)) := Fintype.piFinset (fun _ : Fin (2 * m) ↦ I)
  have hS_pow : ∀ ω : Ω, (S ω) ^ (2 * m) = ∑ idx ∈ J,
      (∏ r : Fin (2 * m), (α (idx r).2.1 * α (idx r).2.2)) *
        (∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω) := fun ω ↦ by
    dsimp only [S]
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hmem_I : ∀ idx ∈ J, ∀ r : Fin (2 * m), idx r ∈ I := fun idx hidx r ↦
    Fintype.mem_piFinset.mp hidx r
  have hx2_bdd : ∀ t : ℤ, ∫ ω, (x t ω) ^ 2 ∂P ≤ Cx ^ (1 / (2 * (m : ℝ))) := fun t ↦ by
    have hev4 : Even (4 * m) := ⟨2 * m, by ring⟩
    have hb := integral_even_pow_mono_bound (k := 2) (m := 4 * m)
      (by norm_num) (by omega) (by decide) hev4 hCx_nn (hx_mem t) (hCx t)
    refine hb.2.trans_eq ?_
    congr 1
    push_cast
    ring
  have hβ_mem : ∀ t k l, MemLp (β t k l) ((2 * m : ℕ) : ℝ≥0∞) P := fun t k l ↦ by
    have hev4 : Even (4 * m) := ⟨2 * m, by ring⟩
    have hmul : MemLp (fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω)
        ((2 * m : ℕ) : ℝ≥0∞) P := by
      have h4 := (hx_mem (t - τ₁ - (k : ℤ))).integrable_norm_pow (Nat.cast_ne_zero.mpr h4m_pos.ne')
      have h4' := (hx_mem (t - τ₂ - (l : ℤ))).integrable_norm_pow (Nat.cast_ne_zero.mpr h4m_pos.ne')
      have haesm : AEStronglyMeasurable
          (fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) P :=
        (hx_mem (t - τ₁ - (k : ℤ))).aestronglyMeasurable.mul
          (hx_mem (t - τ₂ - (l : ℤ))).aestronglyMeasurable
      have hle : ∀ ω, ‖x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω‖ ^ (2 * m) ≤
          ((x (t - τ₁ - (k : ℤ)) ω) ^ (4 * m) + (x (t - τ₂ - (l : ℤ)) ω) ^ (4 * m)) := fun ω ↦ by
        rw [Real.norm_eq_abs, (even_two_mul m).pow_abs, mul_pow]
        have hy : (x (t - τ₁ - (k : ℤ)) ω) ^ (4 * m) =
            ((x (t - τ₁ - (k : ℤ)) ω) ^ (2 * m)) ^ 2 := by
          rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
        have hz : (x (t - τ₂ - (l : ℤ)) ω) ^ (4 * m) =
            ((x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m)) ^ 2 := by
          rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
        rw [hy, hz]
        nlinarith [sq_nonneg ((x (t - τ₁ - (k : ℤ)) ω) ^ (2 * m) -
          (x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m))]
      have hint_dom : Integrable (fun ω ↦
          (x (t - τ₁ - (k : ℤ)) ω) ^ (4 * m) + (x (t - τ₂ - (l : ℤ)) ω) ^ (4 * m)) P := by
        refine Integrable.add ?_ ?_
        · simpa only [Real.norm_eq_abs, hev4.pow_abs] using h4
        · simpa only [Real.norm_eq_abs, hev4.pow_abs] using h4'
      have hint_2m : Integrable (fun ω ↦
          ‖x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω‖ ^ (2 * m)) P := by
        refine hint_dom.mono' (haesm.norm.pow (2 * m)) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact hle ω
      rw [← memLp_norm_rpow_iff haesm (Nat.cast_ne_zero.mpr h2m_pos.ne')
        (ENNReal.natCast_ne_top (2 * m))]
      rw [ENNReal.div_self (Nat.cast_ne_zero.mpr h2m_pos.ne') (ENNReal.natCast_ne_top (2 * m)),
        ENNReal.toReal_natCast, memLp_one_iff_integrable]
      simpa only [Real.rpow_natCast] using hint_2m
    exact hmul.sub (memLp_const _)
  have hβ_bdd : ∀ t k l, ∫ ω, (β t k l ω) ^ (2 * m) ∂P ≤ 2 ^ (2 * m + 1) * Cx := fun t k l ↦ by
    have hev4 : Even (4 * m) := ⟨2 * m, by ring⟩
    let c_kl : ℝ := if t - τ₁ - (k : ℤ) = t - τ₂ - (l : ℤ) then
      ∫ ω', (x (t - τ₁ - (k : ℤ)) ω') ^ 2 ∂P else 0
    have hint_u : Integrable (fun ω ↦
        (x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m)) P := by
      have h1 := (hβ_mem t k l).add (memLp_const c_kl)
      have heq : (fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) =
          (β t k l + fun _ ↦ c_kl) := by
        ext ω; dsimp only [β, c_kl, Pi.add_apply]; ring
      have hmem_m : MemLp (fun ω ↦ x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω)
          ((2 * m : ℕ) : ℝ≥0∞) P := heq ▸ h1
      have h2 := hmem_m.integrable_norm_pow (Nat.cast_ne_zero.mpr h2m_pos.ne')
      simpa only [Real.norm_eq_abs, (even_two_mul m).pow_abs] using h2
    have hmul_int : ∫ ω, (x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m) ∂P ≤ Cx := by
      have hint1 : Integrable (fun ω ↦ (x (t - τ₁ - (k : ℤ)) ω) ^ (4 * m)) P := by
        have h1 :=
          (hx_mem (t - τ₁ - (k : ℤ))).integrable_norm_pow (Nat.cast_ne_zero.mpr h4m_pos.ne')
        simpa only [Real.norm_eq_abs, hev4.pow_abs] using h1
      have hint2 : Integrable (fun ω ↦ (x (t - τ₂ - (l : ℤ)) ω) ^ (4 * m)) P := by
        have h1 :=
          (hx_mem (t - τ₂ - (l : ℤ))).integrable_norm_pow (Nat.cast_ne_zero.mpr h4m_pos.ne')
        simpa only [Real.norm_eq_abs, hev4.pow_abs] using h1
      have hhalf : ∫ ω, (x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m) ∂P ≤
          ∫ ω, ((x (t - τ₁ - (k : ℤ)) ω) ^ (4 * m) +
            (x (t - τ₂ - (l : ℤ)) ω) ^ (4 * m)) / 2 ∂P := by
        refine integral_mono hint_u ((hint1.add hint2).div_const 2) fun ω ↦ ?_
        rw [mul_pow,
          show (x (t - τ₁ - (k : ℤ)) ω) ^ (4 * m) = ((x (t - τ₁ - (k : ℤ)) ω) ^ (2 * m)) ^ 2 by
            rw [← pow_mul, show 2 * m * 2 = 4 * m by ring],
          show (x (t - τ₂ - (l : ℤ)) ω) ^ (4 * m) = ((x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m)) ^ 2 by
            rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]]
        nlinarith [sq_nonneg ((x (t - τ₁ - (k : ℤ)) ω) ^ (2 * m) -
          (x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m))]
      refine hhalf.trans ?_
      rw [integral_div, integral_add hint1 hint2]
      linarith [hCx (t - τ₁ - (k : ℤ)), hCx (t - τ₂ - (l : ℤ))]
    have hc_pow : (Cx ^ (1 / (2 * (m : ℝ)))) ^ (2 * m) = Cx := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hCx_nn]
      have hexp : (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 := by
        push_cast; field_simp
      rw [hexp, Real.rpow_one]
    have hle_pt : ∀ ω : Ω, (β t k l ω) ^ (2 * m) ≤
        2 ^ (2 * m) *
          ((x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m) + Cx) := fun ω ↦ by
      let u := x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω
      have hc_le : |c_kl| ≤ Cx ^ (1 / (2 * (m : ℝ))) := by
        dsimp only [c_kl]
        split_ifs
        · rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hx2_bdd _
        · rw [abs_zero]
          positivity
      have h1 : |u - c_kl| ^ (2 * m) ≤ (|u| + |c_kl|) ^ (2 * m) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_sub u c_kl) (2 * m)
      have h2 : (|u| + |c_kl|) ^ (2 * m) ≤ 2 ^ (2 * m) * (|u| ^ (2 * m) + |c_kl| ^ (2 * m)) := by
        have hmax : (|u| + |c_kl|) ^ (2 * m) ≤ (2 * max |u| |c_kl|) ^ (2 * m) := by
          refine pow_le_pow_left₀ (by positivity) ?_ (2 * m)
          linarith [le_max_left |u| |c_kl|, le_max_right |u| |c_kl|]
        rw [mul_pow] at hmax
        refine hmax.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rcases le_total |u| |c_kl| with huc | hcu
        · rw [max_eq_right huc]; linarith [pow_nonneg (abs_nonneg u) (2 * m)]
        · rw [max_eq_left hcu]; linarith [pow_nonneg (abs_nonneg c_kl) (2 * m)]
      have h3 : |c_kl| ^ (2 * m) ≤ Cx := by
        rw [← hc_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hc_le (2 * m)
      rw [← (even_two_mul m).pow_abs, ← (even_two_mul m).pow_abs u]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right h3 _) (by positivity)))
    have hint_β : Integrable (fun ω ↦ (β t k l ω) ^ (2 * m)) P := by
      have h1 := (hβ_mem t k l).integrable_norm_pow (Nat.cast_ne_zero.mpr h2m_pos.ne')
      simpa only [Real.norm_eq_abs, (even_two_mul m).pow_abs] using h1
    have hint_rhs : Integrable (fun ω ↦
        (2 : ℝ) ^ (2 * m) * ((x (t - τ₁ - (k : ℤ)) ω * x (t - τ₂ - (l : ℤ)) ω) ^ (2 * m) + Cx)) P :=
      (hint_u.add (integrable_const Cx)).const_mul ((2 : ℝ) ^ (2 * m))
    refine (integral_mono hint_β hint_rhs hle_pt).trans ?_
    rw [integral_const_mul, integral_add hint_u (integrable_const Cx), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have hpow_eq : (2 : ℝ) ^ (2 * m) * (Cx + Cx) = 2 ^ (2 * m + 1) * Cx := by
      rw [pow_succ]; ring
    rw [← hpow_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hmul_int Cx) (by positivity)
  have hint_term : ∀ idx ∈ J, Integrable (fun ω ↦
      (∏ r : Fin (2 * m), (α (idx r).2.1 * α (idx r).2.2)) *
        (∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω)) P := fun idx _ ↦ by
    have hpt : ∀ ω : Ω, |∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω| ≤
        (∑ r : Fin (2 * m), (β (idx r).1 (idx r).2.1 (idx r).2.2 ω) ^ (2 * m)) /
          (2 * m : ℝ) := fun ω ↦ by
      have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2m_pos.ne'
      have hw_sum : ∑ _r : Fin (2 * m), ((2 * m : ℕ) : ℝ)⁻¹ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ h2m_ne
      have hAMGM := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin (2 * m) ↦ ((2 * m : ℕ) : ℝ)⁻¹)
        (fun r : Fin (2 * m) ↦ (β (idx r).1 (idx r).2.1 (idx r).2.2 ω) ^ (2 * m))
        (fun _ _ ↦ by positivity) hw_sum (fun r _ ↦ (even_two_mul m).pow_nonneg _)
      have hgm : (∏ r : Fin (2 * m), ((β (idx r).1 (idx r).2.1 (idx r).2.2 ω) ^ (2 * m)) ^
            (((2 * m : ℕ) : ℝ)⁻¹)) =
          ∏ r : Fin (2 * m), |β (idx r).1 (idx r).2.1 (idx r).2.2 ω| := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← (even_two_mul m).pow_abs (β _ _ _ ω), ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ h2m_ne, Real.rpow_one]
      have ham : (∑ r : Fin (2 * m), ((2 * m : ℕ) : ℝ)⁻¹ *
            (β (idx r).1 (idx r).2.1 (idx r).2.2 ω) ^ (2 * m)) =
          (∑ r : Fin (2 * m), (β (idx r).1 (idx r).2.1 (idx r).2.2 ω) ^ (2 * m)) /
            ((2 * m : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, inv_mul_eq_div]
      rw [hgm, ham] at hAMGM
      push_cast at hAMGM
      rwa [Finset.abs_prod]
    have hint_rhs : Integrable (fun ω ↦
        (∑ r : Fin (2 * m), (β (idx r).1 (idx r).2.1 (idx r).2.2 ω) ^ (2 * m)) /
          (2 * m : ℝ)) P := by
      refine (integrable_finsetSum Finset.univ fun r _ ↦ ?_).div_const _
      have h1 := (hβ_mem (idx r).1 (idx r).2.1 (idx r).2.2).integrable_norm_pow
        (Nat.cast_ne_zero.mpr h2m_pos.ne')
      simpa only [Real.norm_eq_abs, (even_two_mul m).pow_abs] using h1
    have haesm_prod : AEStronglyMeasurable
        (fun ω ↦ ∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω) P :=
      Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ (hβ_mem _ _ _).aestronglyMeasurable
    exact (hint_rhs.mono' haesm_prod (ae_of_all _ fun ω ↦
      (Real.norm_eq_abs _).symm ▸ hpt ω)).const_mul _
  have hS_int : ∫ ω, (S ω) ^ (2 * m) ∂P = ∑ idx ∈ J,
      (∏ r : Fin (2 * m), (α (idx r).2.1 * α (idx r).2.2)) *
        ∫ ω, ∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω ∂P := by
    simp_rw [hS_pow]
    rw [integral_finsetSum J hint_term]
    exact Finset.sum_congr rfl fun idx _ ↦ integral_const_mul _ _
  have hS_eq' : (fun ω ↦ (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
      ((∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω) *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω) -
        ∫ ω', (∑ k ∈ Finset.range L, α k * x (t - τ₁ - (k : ℤ)) ω') *
          (∑ l ∈ Finset.range L, α l * x (t - τ₂ - (l : ℤ)) ω') ∂P)) ^ (2 * m)) =
      fun ω ↦ (S ω) ^ (2 * m) := funext fun ω ↦ congrArg (· ^ (2 * m)) (hS_eq ω)
  rw [hS_eq', hS_int]
  let idx_x : (Fin (2 * m) → ℤ × (ℕ × ℕ)) → Fin (2 * (2 * m)) → ℤ := fun idx r ↦
    if r.1 % 2 = 0 then (idx ⟨r.1 / 2, by omega⟩).1 - τ₁ - ((idx ⟨r.1 / 2, by omega⟩).2.1 : ℤ)
    else (idx ⟨r.1 / 2, by omega⟩).1 - τ₂ - ((idx ⟨r.1 / 2, by omega⟩).2.2 : ℤ)
  have hgood_vanish : ∀ idx ∈ J,
      (∃ r₀ : Fin (2 * m),
        ∀ s : Fin (2 * m), s ≠ r₀ →
          (idx s).1 - τ₁ - ((idx s).2.1 : ℤ) ≠ (idx r₀).1 - τ₁ - ((idx r₀).2.1 : ℤ) ∧
          (idx s).1 - τ₂ - ((idx s).2.2 : ℤ) ≠ (idx r₀).1 - τ₁ - ((idx r₀).2.1 : ℤ) ∧
          (idx s).1 - τ₁ - ((idx s).2.1 : ℤ) ≠ (idx r₀).1 - τ₂ - ((idx r₀).2.2 : ℤ) ∧
          (idx s).1 - τ₂ - ((idx s).2.2 : ℤ) ≠ (idx r₀).1 - τ₂ - ((idx r₀).2.2 : ℤ)) →
      ∫ ω, ∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω ∂P = 0 := by
    intro idx _ ⟨r₀, hother⟩
    have hprod_eq : (fun ω ↦ ∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω) =
        fun ω ↦ ∏ r : Fin (2 * m),
          (x (idx_x idx ⟨2 * r.1, by omega⟩) ω * x (idx_x idx ⟨2 * r.1 + 1, by omega⟩) ω -
            if idx_x idx ⟨2 * r.1, by omega⟩ = idx_x idx ⟨2 * r.1 + 1, by omega⟩ then
              ∫ ω', (x (idx_x idx ⟨2 * r.1, by omega⟩) ω') ^ 2 ∂P else 0) := by
      ext ω
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have he1 : (2 * r.1) % 2 = 0 := by omega
      have he2 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * r.1) / 2 = r.1 := by omega
      have hd2 : (2 * r.1 + 1) / 2 = r.1 := by omega
      dsimp only [β, idx_x]
      simp only [he1, ↓reduceIte, he2, hd1, hd2, Fin.eta]
    rw [hprod_eq]
    refine integral_prod_pairs_eq_zero_of_isolated_block h2m_pos hx_ind hx_mean
      (show ∀ t : ℤ, MemLp (x t) (((2 * (2 * m) : ℕ) : ℝ≥0∞)) P by
        simpa [show 2 * (2 * m) = 4 * m by ring] using hx_mem)
      (idx_x idx) ⟨r₀, fun r hr1 hr2 ↦ ?_⟩
    let s : Fin (2 * m) := ⟨r.1 / 2, by omega⟩
    have hs_ne : s ≠ r₀ := by
      intro heq
      have hval : r.1 / 2 = r₀.1 := congrArg Fin.val heq
      omega
    have ho := hother s hs_ne
    dsimp only [idx_x]
    have he_r01 : (2 * r₀.1) % 2 = 0 := by omega
    have he_r02 : (2 * r₀.1 + 1) % 2 ≠ 0 := by omega
    have hd_r01 : (2 * r₀.1) / 2 = r₀.1 := by omega
    have hd_r02 : (2 * r₀.1 + 1) / 2 = r₀.1 := by omega
    simp only [he_r01, ↓reduceIte, he_r02, hd_r01, hd_r02, Fin.eta]
    split_ifs
    · exact ⟨ho.1, ho.2.2.1⟩
    · exact ⟨ho.2.1, ho.2.2.2⟩
  let goodK : Finset (Fin (2 * m) → ℕ × ℕ) :=
    Fintype.piFinset (fun _ : Fin (2 * m) ↦ K ×ˢ K)
  let goodT : Finset (Fin (2 * m) → ℤ) := Fintype.piFinset (fun _ : Fin (2 * m) ↦ T)
  let badT : (Fin (2 * m) → ℕ × ℕ) → Finset (Fin (2 * m) → ℤ) := fun k_idx ↦
    goodT.filter fun t_idx : Fin (2 * m) → ℤ ↦
      ∀ r : Fin (2 * m), ∃ s : Fin (2 * m), s ≠ r ∧
        (t_idx s - τ₁ - ((k_idx s).1 : ℤ) = t_idx r - τ₁ - ((k_idx r).1 : ℤ) ∨
         t_idx s - τ₂ - ((k_idx s).2 : ℤ) = t_idx r - τ₁ - ((k_idx r).1 : ℤ) ∨
         t_idx s - τ₁ - ((k_idx s).1 : ℤ) = t_idx r - τ₂ - ((k_idx r).2 : ℤ) ∨
         t_idx s - τ₂ - ((k_idx s).2 : ℤ) = t_idx r - τ₂ - ((k_idx r).2 : ℤ))
  have hcount_per_k : ∀ k_idx : Fin (2 * m) → ℕ × ℕ,
      (badT k_idx).card ≤ (2 * m) ^ (2 * m) * 4 ^ (2 * m) * N ^ m := by
    intro k_idx
    by_cases hN0 : N = 0
    · subst hN0
      have hTe : T = ∅ := by simp [T]
      have hge : goodT = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun t ht ↦ ?_
        have hm0 := Fintype.mem_piFinset.mp ht ⟨0, by omega⟩
        rw [hTe] at hm0
        exact Finset.notMem_empty _ hm0
      change (goodT.filter _).card ≤ _
      rw [hge, Finset.filter_empty, Finset.card_empty]
      exact Nat.zero_le _
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      let derangeF : Finset (Fin (2 * m) → Fin (2 * m)) :=
        Finset.univ.filter fun f : Fin (2 * m) → Fin (2 * m) ↦ ∀ r, f r ≠ r
      let choiceSet : Finset (Fin (2 * m) → Fin 2 × Fin 2) := Finset.univ
      let roots : (Fin (2 * m) → Fin (2 * m)) → Finset (Fin (2 * m)) := fun f ↦
        Finset.univ.filter fun r : Fin (2 * m) ↦
          (∃ p : ℕ, 0 < p ∧ f^[p] r = r) ∧
            ∀ k : ℕ, r.1 ≤ (f^[k] r).1
      have hroots_card : ∀ f ∈ derangeF, (roots f).card ≤ m := by
        intro f hf
        have hf_ne : ∀ r, f r ≠ r := (Finset.mem_filter.mp hf).2
        have hdisj : ∀ r₁ ∈ roots f, ∀ r₂ ∈ roots f, r₁ ≠ r₂ →
            Disjoint ({r₁, f r₁} : Finset (Fin (2 * m))) {r₂, f r₂} := by
          intro r₁ hr₁ r₂ hr₂ hne
          obtain ⟨⟨p₁, hp₁, hcy₁⟩, hmin₁⟩ := (Finset.mem_filter.mp hr₁).2
          obtain ⟨⟨p₂, hp₂, hcy₂⟩, hmin₂⟩ := (Finset.mem_filter.mp hr₂).2
          have horbit_eq : ∀ {a b : Fin (2 * m)}, a ∈ roots f → b ∈ roots f →
              (∃ k : ℕ, f^[k] a = b) → a = b := by
            intro a b ha hb ⟨k, hkab⟩
            obtain ⟨⟨pa, hpa, hca⟩, hma⟩ := (Finset.mem_filter.mp ha).2
            obtain ⟨⟨pb, hpb, hcb⟩, hmb⟩ := (Finset.mem_filter.mp hb).2
            have hle1 : a.1 ≤ b.1 := hkab ▸ hma k
            have hk_mod : ∃ q : ℕ, k ≤ q * pa := ⟨k, by
              calc k = k * 1 := (mul_one k).symm
                _ ≤ k * pa := Nat.mul_le_mul_left k hpa⟩
            obtain ⟨q, hq⟩ := hk_mod
            have hback : f^[q * pa - k] b = a := by
              rw [← hkab, ← Function.iterate_add_apply, Nat.sub_add_cancel hq]
              clear hle1 hmb hcb hkab hq
              induction q with
              | zero => simp
              | succ q ih =>
                rw [Nat.add_mul, one_mul, Function.iterate_add_apply, hca, ih]
            have hle2 : b.1 ≤ a.1 := hback ▸ hmb (q * pa - k)
            exact Fin.ext (le_antisymm hle1 hle2)
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h2 | h2
          · exact hne h2
          · exact hne (horbit_eq hr₂ hr₁ ⟨1, by simpa using h2.symm⟩).symm
          · exact hne (horbit_eq hr₁ hr₂ ⟨1, by simpa using h2⟩)
          · have hfr : f r₁ = f r₂ := h2
            have hr2_orb : ∃ k : ℕ, f^[k] r₁ = r₂ := by
              have hc : f^[p₂] r₂ = r₂ := hcy₂
              cases p₂ with
              | zero => exact False.elim (Nat.lt_irrefl 0 hp₂)
              | succ q₂ =>
                refine ⟨q₂ + 1, ?_⟩
                rw [Function.iterate_succ_apply, hfr, ← Function.iterate_succ_apply]
                exact hc
            exact hne (horbit_eq hr₁ hr₂ hr2_orb)
        have hsum_pairs : ∑ r ∈ roots f, ({r, f r} : Finset (Fin (2 * m))).card ≤ 2 * m := by
          have hun : (roots f).biUnion (fun r ↦ ({r, f r} : Finset (Fin (2 * m)))) ⊆ Finset.univ :=
            Finset.subset_univ _
          calc
            ∑ r ∈ roots f, ({r, f r} : Finset (Fin (2 * m))).card
                = ((roots f).biUnion (fun r ↦ ({r, f r} : Finset (Fin (2 * m))))).card := by
                  symm
                  exact Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne ↦ hdisj r₁ hr₁ r₂ hr₂ hne
            _ ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_le_card hun
            _ = 2 * m := Fintype.card_fin (2 * m)
        have h2mul : 2 * (roots f).card ≤ 2 * m := by
          calc
            2 * (roots f).card = ∑ _r ∈ roots f, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ r ∈ roots f, ({r, f r} : Finset (Fin (2 * m))).card := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                exact (Finset.card_pair (hf_ne r).symm).symm
            _ ≤ 2 * m := hsum_pairs
        omega
      have hreaches : ∀ f : Fin (2 * m) → Fin (2 * m), ∀ r : Fin (2 * m),
          ∃ n : ℕ, f^[n] r ∈ roots f := by
        intro f r
        let S : Finset (Fin (2 * m)) := Finset.univ.filter fun y ↦ ∃ k : ℕ, f^[k] r = y ∧
          (∃ p : ℕ, 0 < p ∧ f^[p] y = y)
        have hS_ne : S.Nonempty := by
          have hnotinj : ¬ Function.Injective (fun k : Fin (2 * m + 1) ↦ f^[k.1] r) := by
            intro hinj
            have hle := Fintype.card_le_of_injective _ hinj
            simp at hle
          rw [Function.Injective] at hnotinj
          push Not at hnotinj
          obtain ⟨a, b, hab, hne⟩ := hnotinj
          wlog hlt : a.1 < b.1 generalizing a b
          · exact this b a hab.symm hne.symm
              (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
          refine ⟨f^[a.1] r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1, rfl, b.1 - a.1,
            Nat.sub_pos_of_lt hlt, ?_⟩⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab]
        obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := S.exists_min_image Fin.val hS_ne
        have hy₀_ex := (Finset.mem_filter.mp hy₀_mem).2
        let n₀ : ℕ := Classical.choose hy₀_ex
        have hn₀ : f^[n₀] r = y₀ ∧ ∃ p : ℕ, 0 < p ∧ f^[p] y₀ = y₀ :=
          Classical.choose_spec hy₀_ex
        refine ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · rw [hn₀.1]; exact hn₀.2
        · intro k
          let z := f^[k] (f^[n₀] r)
          have hzS : z ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + n₀,
              Function.iterate_add_apply f k n₀ r, ?_⟩
            obtain ⟨p, hp, hpy⟩ := hn₀.2
            refine ⟨p, hp, ?_⟩
            change f^[p] (f^[k] (f^[n₀] r)) = f^[k] (f^[n₀] r)
            rw [hn₀.1, ← Function.iterate_add_apply, Nat.add_comm p k,
              Function.iterate_add_apply, hpy]
          have hle := hy₀_min z hzS
          simpa [z, hn₀.1] using hle
      let B : Finset (Σ f : Fin (2 * m) → Fin (2 * m),
          (Fin (2 * m) → Fin 2 × Fin 2) × (roots f → ℤ)) :=
        derangeF.sigma fun f ↦ choiceSet ×ˢ Fintype.piFinset (fun _ : roots f ↦ T)
      let evalShift : Fin (2 * m) → Fin 2 → ℤ := fun r b ↦
        if b = 0 then τ₁ + (k_idx r).1 else τ₂ + (k_idx r).2
      let recon : (Σ f : Fin (2 * m) → Fin (2 * m),
          (Fin (2 * m) → Fin 2 × Fin 2) × (roots f → ℤ)) → (Fin (2 * m) → ℤ) :=
        fun ⟨f, c, val⟩ r ↦
          let n := Nat.find (hreaches f r)
          val ⟨f^[n] r, Nat.find_spec (hreaches f r)⟩ +
            ∑ j ∈ Finset.range n,
              (evalShift (f^[j] r) (c (f^[j] r)).1 - evalShift (f^[j + 1] r) (c (f^[j] r)).2)
      have hbad_sub : badT k_idx ⊆ B.image recon := by
        intro t_idx ht_idx
        obtain ⟨ht_mem, ht_pair⟩ := Finset.mem_filter.mp ht_idx
        have hch : ∀ r : Fin (2 * m), ∃ (s : Fin (2 * m)) (c : Fin 2 × Fin 2),
            s ≠ r ∧ t_idx r - evalShift r c.1 = t_idx s - evalShift s c.2 := by
          intro r
          obtain ⟨s, hne, hor⟩ := ht_pair r
          rcases hor with h | h | h | h
          · exact ⟨s, (0, 0), hne, by simp [evalShift]; linarith⟩
          · exact ⟨s, (0, 1), hne, by simp [evalShift]; linarith⟩
          · exact ⟨s, (1, 0), hne, by simp [evalShift]; linarith⟩
          · exact ⟨s, (1, 1), hne, by simp [evalShift]; linarith⟩
        let f : Fin (2 * m) → Fin (2 * m) := fun r ↦ Classical.choose (hch r)
        let c : Fin (2 * m) → Fin 2 × Fin 2 := fun r ↦
          Classical.choose (Classical.choose_spec (hch r))
        have hf_ne : ∀ r, f r ≠ r := fun r ↦
          (Classical.choose_spec (Classical.choose_spec (hch r))).1
        have hrel : ∀ r, t_idx r - t_idx (f r) = evalShift r (c r).1 - evalShift (f r) (c r).2 := by
          intro r
          have heq := (Classical.choose_spec (Classical.choose_spec (hch r))).2
          linarith
        let val : roots f → ℤ := fun a ↦ t_idx a.1
        refine Finset.mem_image.mpr ⟨⟨f, c, val⟩, ?_, ?_⟩
        · refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Fintype.mem_piFinset.mpr fun a ↦ Fintype.mem_piFinset.mp ht_mem a.1⟩⟩
        · ext r
          dsimp only [recon]
          set n := Nat.find (hreaches f r)
          have htele : ∑ j ∈ Finset.range n,
              (evalShift (f^[j] r) (c (f^[j] r)).1 - evalShift (f^[j + 1] r) (c (f^[j] r)).2) =
              t_idx r - t_idx (f^[n] r) := by
            have hsum_eq : ∑ j ∈ Finset.range n,
                (evalShift (f^[j] r) (c (f^[j] r)).1 - evalShift (f^[j + 1] r) (c (f^[j] r)).2) =
                ∑ j ∈ Finset.range n, (t_idx (f^[j] r) - t_idx (f^[j + 1] r)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Function.iterate_succ_apply' f j r, hrel (f^[j] r)]
            rw [hsum_eq, Finset.sum_range_sub' (fun j ↦ t_idx (f^[j] r)) n,
              Function.iterate_zero_apply]
          rw [htele]
          dsimp only [val]
          ring
      have hB_card : B.card ≤ (2 * m) ^ (2 * m) * 4 ^ (2 * m) * N ^ m := by
        simp only [B, Finset.card_sigma, Finset.card_product]
        have hterm : ∀ f ∈ derangeF,
            choiceSet.card * (Fintype.piFinset (fun _ : roots f ↦ T)).card ≤
              4 ^ (2 * m) * N ^ m := by
          intro f hf
          have hrc := hroots_card f hf
          have hch_card : choiceSet.card = 4 ^ (2 * m) := by
            simp [choiceSet, Fintype.card_prod, Fintype.card_fin]
          have hpi_card : (Fintype.piFinset (fun _ : roots f ↦ T)).card = N ^ (roots f).card := by
            simp [Fintype.card_piFinset, hTcard]
          rw [hch_card, hpi_card]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNpos hrc)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        have hder_card : derangeF.card ≤ (2 * m) ^ (2 * m) := by
          refine (Finset.card_filter_le _ _).trans_eq ?_
          simp [Fintype.card_fin]
        calc
          derangeF.card * (4 ^ (2 * m) * N ^ m)
              ≤ (2 * m) ^ (2 * m) * (4 ^ (2 * m) * N ^ m) := Nat.mul_le_mul_right _ hder_card
          _ = (2 * m) ^ (2 * m) * 4 ^ (2 * m) * N ^ m := by ring
      exact (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans hB_card)
  have hterm_le : ∀ idx ∈ J,
      (∏ r : Fin (2 * m), (α (idx r).2.1 * α (idx r).2.2)) *
          ∫ ω, ∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω ∂P ≤
        if (fun r ↦ (idx r).1) ∈ badT (fun r ↦ (idx r).2) then
          (∏ r : Fin (2 * m), (|α (idx r).2.1| * |α (idx r).2.2|)) *
            (2 ^ (2 * m + 1) * Cx) else 0 := by
    intro idx hidx
    by_cases hbad : (fun r ↦ (idx r).1) ∈ badT (fun r ↦ (idx r).2)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbad h]
      have hprod_le : |(∏ r : Fin (2 * m), (α (idx r).2.1 * α (idx r).2.2)) *
          ∫ ω, ∏ r : Fin (2 * m), β (idx r).1 (idx r).2.1 (idx r).2.2 ω ∂P| ≤
          (∏ r : Fin (2 * m), (|α (idx r).2.1| * |α (idx r).2.2|)) * (2 ^ (2 * m + 1) * Cx) := by
        rw [abs_mul, Finset.abs_prod]
        simp_rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_prod_fin_pow_le h2m_pos (fun r ↦ hβ_mem _ _ _)
            (fun r ↦ hβ_bdd _ _ _) (even_two_mul m))
          (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact (le_abs_self _).trans hprod_le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbad]
      have ht_mem : (fun r ↦ (idx r).1) ∈ goodT :=
        Fintype.mem_piFinset.mpr fun r ↦ (Finset.mem_product.mp (hmem_I idx hidx r)).1
      have hsingle : ∃ r₀ : Fin (2 * m), ∀ s : Fin (2 * m), s ≠ r₀ →
          (idx s).1 - τ₁ - ((idx s).2.1 : ℤ) ≠ (idx r₀).1 - τ₁ - ((idx r₀).2.1 : ℤ) ∧
          (idx s).1 - τ₂ - ((idx s).2.2 : ℤ) ≠ (idx r₀).1 - τ₁ - ((idx r₀).2.1 : ℤ) ∧
          (idx s).1 - τ₁ - ((idx s).2.1 : ℤ) ≠ (idx r₀).1 - τ₂ - ((idx r₀).2.2 : ℤ) ∧
          (idx s).1 - τ₂ - ((idx s).2.2 : ℤ) ≠ (idx r₀).1 - τ₂ - ((idx r₀).2.2 : ℤ) := by
        by_contra hall
        push Not at hall
        refine hbad (Finset.mem_filter.mpr ⟨ht_mem, fun r₀ ↦ ?_⟩)
        obtain ⟨s, hs_ne, hs_eq⟩ := hall r₀
        refine ⟨s, hs_ne, ?_⟩
        by_contra hnot
        push Not at hnot
        exact hnot.2.2.2 (hs_eq hnot.1 hnot.2.1 hnot.2.2.1)
      rw [hgood_vanish idx hidx hsingle, mul_zero]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  let Jgood : Finset (Fin (2 * m) → ℤ × (ℕ × ℕ)) :=
    J.filter fun idx ↦ (fun r ↦ (idx r).1) ∈ badT (fun r ↦ (idx r).2)
  have hfilt : ∑ idx ∈ J, (if (fun r ↦ (idx r).1) ∈ badT (fun r ↦ (idx r).2) then
        (∏ r : Fin (2 * m), (|α (idx r).2.1| * |α (idx r).2.2|)) * (2 ^ (2 * m + 1) * Cx) else 0) =
      ∑ idx ∈ Jgood,
        (∏ r : Fin (2 * m), (|α (idx r).2.1| * |α (idx r).2.2|)) * (2 ^ (2 * m + 1) * Cx) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  let Jpair : Finset (Σ _k_idx : Fin (2 * m) → ℕ × ℕ, Fin (2 * m) → ℤ) :=
    goodK.sigma badT
  have hbij : ∑ idx ∈ Jgood,
        (∏ r : Fin (2 * m), (|α (idx r).2.1| * |α (idx r).2.2|)) * (2 ^ (2 * m + 1) * Cx) =
      ∑ p ∈ Jpair,
        (∏ r : Fin (2 * m), (|α (p.1 r).1| * |α (p.1 r).2|)) * (2 ^ (2 * m + 1) * Cx) := by
    refine Finset.sum_bij (fun idx _ ↦ ⟨fun r ↦ (idx r).2, fun r ↦ (idx r).1⟩)
      (fun idx hidx ↦ ?_)
      (fun a _ b _ hab ↦ funext fun r ↦ by
        have h1 : (fun r ↦ (a r).2) = (fun r ↦ (b r).2) := by
          injection hab
        have h2 : (fun r ↦ (a r).1) = (fun r ↦ (b r).1) := by
          have := Sigma.ext_iff.mp hab
          exact eq_of_heq this.2
        exact Prod.ext (congrFun h2 r) (congrFun h1 r))
      (fun p hp ↦ ⟨fun r ↦ (p.2 r, p.1 r), ?_, rfl⟩)
      (fun _ _ ↦ rfl)
    · have hp := Finset.mem_filter.mp hidx
      exact Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦
        (Finset.mem_product.mp (hmem_I idx hp.1 r)).2, hp.2⟩
    · have hp := Finset.mem_sigma.mp hp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp.2).1 r,
         Fintype.mem_piFinset.mp hp.1 r⟩, hp.2⟩
  rw [hbij, ← Finset.sum_sigma' (s := goodK) (t := badT)
    (f := fun k_idx _t_idx ↦ (∏ r : Fin (2 * m), (|α (k_idx r).1| * |α (k_idx r).2|)) *
      (2 ^ (2 * m + 1) * Cx))]
  have hsum_inner : ∀ k_idx ∈ goodK,
      ∑ _t_idx ∈ badT k_idx,
          (∏ r : Fin (2 * m), (|α (k_idx r).1| * |α (k_idx r).2|)) * (2 ^ (2 * m + 1) * Cx) ≤
        ((2 * m : ℝ) ^ (2 * m) * 4 ^ (2 * m) * (N : ℝ) ^ m) *
          ((∏ r : Fin (2 * m), (|α (k_idx r).1| * |α (k_idx r).2|)) * (2 ^ (2 * m + 1) * Cx)) := by
    intro k_idx _
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity))
    exact_mod_cast hcount_per_k k_idx
  refine (Finset.sum_le_sum hsum_inner).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hα_sum : ∑ k_idx ∈ goodK, ∏ r : Fin (2 * m), (|α (k_idx r).1| * |α (k_idx r).2|) =
      (∑ k ∈ K, |α k|) ^ (4 * m) := by
    have h1 : ∑ k_idx ∈ goodK, ∏ r : Fin (2 * m), (|α (k_idx r).1| * |α (k_idx r).2|) =
        (∑ p ∈ K ×ˢ K, |α p.1| * |α p.2|) ^ (2 * m) := by
      rw [Finset.sum_pow']
    have h2 : ∑ p ∈ K ×ˢ K, |α p.1| * |α p.2| = (∑ k ∈ K, |α k|) ^ 2 := by
      rw [Finset.sum_product' K K (fun k l ↦ |α k| * |α l|), sq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2, ← pow_mul, show 2 * (2 * m) = 4 * m by ring]
  rw [hα_sum]
  have hpow_le_8 :
      (2 * m : ℝ) ^ (2 * m) * 4 ^ (2 * m) * 2 ^ (2 * m + 1) ≤ (8 * m : ℝ) ^ (4 * m) := by
    have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h4_le : (4 : ℝ) ^ (2 * m) ≤ (4 * m : ℝ) ^ (2 * m) := by
      gcongr; linarith
    have h4m_eq : (4 * m : ℝ) ^ (4 * m) =
        (2 * m : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (4 * m : ℝ) ^ (2 * m) := by
      rw [show (4 * m : ℕ) = 2 * m + 2 * m by ring, pow_add,
        show (4 * (m : ℝ)) = 2 * (2 * m) by ring, mul_pow]
      ring
    have h2_le : (2 : ℝ) ^ (2 * m + 1) ≤ 2 ^ (4 * m) * 2 ^ (2 * m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h8_eq : (8 * m : ℝ) ^ (4 * m) = (2 : ℝ) ^ (4 * m) * (4 * m : ℝ) ^ (4 * m) := by
      rw [show (8 * m : ℝ) = 2 * (4 * m) by ring, mul_pow]
    calc
      (2 * m : ℝ) ^ (2 * m) * 4 ^ (2 * m) * 2 ^ (2 * m + 1)
          ≤ (2 * m : ℝ) ^ (2 * m) * (4 * m : ℝ) ^ (2 * m) * (2 ^ (4 * m) * 2 ^ (2 * m)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4_le (by positivity)) h2_le
              (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (4 * m) * ((2 * m : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (4 * m : ℝ) ^ (2 * m)) := by
            ring
      _ = (8 * m : ℝ) ^ (4 * m) := by rw [← h4m_eq, ← h8_eq]
  have hα_nn : 0 ≤ (∑ k ∈ K, |α k|) ^ (4 * m) :=
    pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _
  have hN_nn : 0 ≤ (N : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg N) m
  calc
    ((2 * m : ℝ) ^ (2 * m) * 4 ^ (2 * m) * (N : ℝ) ^ m) *
        ((∑ k ∈ K, |α k|) ^ (4 * m) * (2 ^ (2 * m + 1) * Cx))
        = ((2 * m : ℝ) ^ (2 * m) * 4 ^ (2 * m) * 2 ^ (2 * m + 1)) *
            ((∑ k ∈ K, |α k|) ^ (4 * m) * Cx * (N : ℝ) ^ m) := by ring
    _ ≤ (8 * m : ℝ) ^ (4 * m) * ((∑ k ∈ K, |α k|) ^ (4 * m) * Cx * (N : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hpow_le_8 (mul_nonneg (mul_nonneg hα_nn hCx_nn) hN_nn)
    _ = ((8 * m : ℝ) ^ (4 * m) * (∑ k ∈ Finset.range L, |α k|) ^ (4 * m) * Cx) * (N : ℝ) ^ m := by
          ring

/-- Fatou passage to the limit for even integer moments of almost-everywhere convergent random
variables on a measure space. -/
lemma integral_even_pow_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {S : ℕ → Ω → ℝ} {S_inf : Ω → ℝ}
    (hmeas_S : ∀ L : ℕ, AEStronglyMeasurable (S L) P)
    (hmeas_inf : AEStronglyMeasurable S_inf P)
    (htend : ∀ᵐ ω ∂P, Filter.Tendsto (fun L ↦ S L ω) Filter.atTop (nhds (S_inf ω)))
    {B : ℕ → ℝ} {B_inf : ℝ} (hB_nn : 0 ≤ B_inf)
    (hB_tend : Filter.Tendsto B Filter.atTop (nhds B_inf))
    (hS_bdd : ∀ L : ℕ, Integrable (fun ω ↦ (S L ω) ^ (2 * m)) P ∧
      ∫ ω, (S L ω) ^ (2 * m) ∂P ≤ B L) :
    Integrable (fun ω ↦ (S_inf ω) ^ (2 * m)) P ∧ ∫ ω, (S_inf ω) ^ (2 * m) ∂P ≤ B_inf := by
  have h2m_pos : 0 < 2 * m := by omega
  let F : ℕ → Ω → ℝ≥0∞ := fun L ω ↦ ENNReal.ofReal ((S L ω) ^ (2 * m))
  let F_inf : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((S_inf ω) ^ (2 * m))
  have hF_meas : ∀ L : ℕ, AEMeasurable (F L) P := fun L ↦
    ((hmeas_S L).pow (2 * m)).aemeasurable.ennreal_ofReal
  have hlim_ae : ∀ᵐ ω ∂P, Filter.liminf (fun L ↦ F L ω) Filter.atTop = F_inf ω := by
    filter_upwards [htend] with ω hω
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_pow (2 * m)).continuousAt.tendsto.comp hω)).liminf_eq
  have hlint_eq : ∫⁻ ω, F_inf ω ∂P = ∫⁻ ω, Filter.liminf (fun L ↦ F L ω) Filter.atTop ∂P :=
    lintegral_congr_ae (hlim_ae.mono fun _ h ↦ h.symm)
  have hfatou : ∫⁻ ω, F_inf ω ∂P ≤ Filter.liminf (fun L ↦ ∫⁻ ω, F L ω ∂P) Filter.atTop := by
    rw [hlint_eq]
    exact lintegral_liminf_le' hF_meas
  have hL_le : ∀ L : ℕ, ∫⁻ ω, F L ω ∂P ≤ ENNReal.ofReal (B L) := fun L ↦ by
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (S L ω) ^ (2 * m) :=
      ae_of_all _ fun _ ↦ (even_two_mul m).pow_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hS_bdd L).1 hnn]
    exact ENNReal.ofReal_le_ofReal (hS_bdd L).2
  have hB_enn : Filter.Tendsto (fun L ↦ ENNReal.ofReal (B L)) Filter.atTop
      (nhds (ENNReal.ofReal B_inf)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_tend
  have hliminf_le : Filter.liminf (fun L ↦ ∫⁻ ω, F L ω ∂P) Filter.atTop ≤ ENNReal.ofReal B_inf := by
    calc
      Filter.liminf (fun L ↦ ∫⁻ ω, F L ω ∂P) Filter.atTop
          ≤ Filter.liminf (fun L ↦ ENNReal.ofReal (B L)) Filter.atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall hL_le)
      _ = ENNReal.ofReal B_inf := hB_enn.liminf_eq
  have hfin : ∫⁻ ω, F_inf ω ∂P ≤ ENNReal.ofReal B_inf := hfatou.trans hliminf_le
  have hint_inf : Integrable (fun ω ↦ (S_inf ω) ^ (2 * m)) P := by
    refine ⟨hmeas_inf.pow (2 * m), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (even_two_mul m).pow_nonneg _)]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_inf, ?_⟩
  have hnn_inf : 0 ≤ᵐ[P] fun ω ↦ (S_inf ω) ^ (2 * m) :=
    ae_of_all _ fun _ ↦ (even_two_mul m).pow_nonneg _
  have heq := ofReal_integral_eq_lintegral_ofReal hint_inf hnn_inf
  rw [← heq] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hfin


end Papers.arxiv_2112_10319.FIRLeastSquares
