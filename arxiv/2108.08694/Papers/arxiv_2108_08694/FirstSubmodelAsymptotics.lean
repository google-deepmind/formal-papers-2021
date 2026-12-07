module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Basic
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# First BPS Submodel Asymptotics, Cutoffs, and Finite Energy

Hypergeometric polynomial termination in even spatial dimensions (and non-termination in odd
dimensions), topological-charge cutoff scaling, exact compacton cutoff identification, divergence
of the cutoff for `s ≥ d`, algebraic and super-exponential tail bounds, total energy finiteness,
and dimension monotonicity of critical (`s = d`) profiles for the first BPS Skyrme submodel.
-/

public section

namespace Papers.arxiv_2108_08694

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Hypergeometric Polynomial Termination in Even Dimension -/

/-- For even spatial dimension `d = 2 * k` (`1 ≤ k`), the hypergeometric function
`₂F₁(1 - d / 2, b; c; z)` reduces to a finite polynomial of degree `< k`. -/
theorem ordinaryHypergeometric_even_dim_eq_sum {k : ℕ} (hk : 1 ≤ k) (b c z : ℝ) :
    ordinaryHypergeometric (1 - ((2 * k : ℕ) : ℝ) / 2) b c z =
      ∑ n ∈ Finset.range k,
        ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-((k - 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval c)⁻¹) * z ^ n := by
  have hcast : 1 - ((2 * k : ℕ) : ℝ) / 2 = -((k - 1 : ℕ) : ℝ) := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    push_cast; linarith
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  simp only [smul_eq_mul, hcast]
  refine tsum_eq_sum fun n hn ↦ ?_
  have hkn : k - 1 < n := by
    have hnk : ¬ n < k := by simpa only [Finset.mem_range] using hn
    omega
  have hzero := ordinaryHypergeometricSeries_eq_zero_of_neg_nat (𝔸 := ℝ)
    (-((k - 1 : ℕ) : ℝ)) b c (Or.inl (by ring)) hkn
  have happ : (ordinaryHypergeometricSeries ℝ (-((k - 1 : ℕ) : ℝ)) b c n fun _ ↦ z) = 0 := by
    rw [hzero]; rfl
  rwa [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] at happ

/-- Even-dimensional polynomial specialization of `firstSubmodelImplicitNe (2 * k) s θ`. -/
theorem firstSubmodelImplicitNe_even_dim_eq_sum {k : ℕ} (hk : 1 ≤ k) (s θ : ℝ) :
    firstSubmodelImplicitNe (2 * k) s θ =
      (Real.sin (θ / 2) ^ ((2 * k : ℕ) - s : ℝ) / ((2 * k : ℕ) - s : ℝ)) *
        ∑ n ∈ Finset.range k,
          ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-((k - 1 : ℕ) : ℝ)) *
            (ascPochhammer ℝ n).eval (((2 * k : ℕ) - s : ℝ) / 2) *
            ((ascPochhammer ℝ n).eval ((2 + (2 * k : ℕ) - s : ℝ) / 2))⁻¹) *
          (Real.sin (θ / 2) ^ 2) ^ n := by
  rw [firstSubmodelImplicitNe_apply, ordinaryHypergeometric_even_dim_eq_sum hk]

/-- For odd spatial dimension `d` and non-pole `b, c`, every term of the hypergeometric series
`₂F₁(1 - d / 2, b; c; ·)` is nonzero, so the series does not terminate. -/
theorem ordinaryHypergeometricSeries_odd_dim_ne_zero {d : ℕ} (hd : Odd d) {b c : ℝ}
    (hb : ∀ m : ℕ, (m : ℝ) ≠ -b) (hc : ∀ m : ℕ, (m : ℝ) ≠ -c) (n : ℕ) :
    ordinaryHypergeometricSeries ℝ (1 - (d : ℝ) / 2) b c n ≠ 0 := by
  rw [ne_eq, ordinaryHypergeometricSeries_eq_zero_iff]
  rintro ⟨m, _, hm | hm | hm⟩
  · obtain ⟨k, rfl⟩ := hd
    have hEq : (2 * m + 1 : ℕ) = 2 * k := by
      have hreal : (2 * (m : ℝ) + 1 : ℝ) = 2 * (k : ℝ) := by
        push_cast at hm
        linarith
      exact_mod_cast hreal
    omega
  · exact hb m hm
  · exact hc m hm

/-- Non-termination of the `firstSubmodelImplicitNe` hypergeometric series for odd `d` and
`s < d`. This directly refutes `arXiv:2108.08694v3` line 330 (see `README.md`
`## Formalization Notes`), which claims
that the `₂F₁` series in eq. (18) always terminates for every `d ∈ ℕ`. -/
theorem firstSubmodelImplicitNe_series_odd_dim_ne_zero {d : ℕ} (hd : Odd d) (s : ℝ) (hsd : s < d)
    (n : ℕ) :
    ordinaryHypergeometricSeries ℝ (1 - (d : ℝ) / 2) (((d : ℝ) - s) / 2)
      ((2 + (d : ℝ) - s) / 2) n ≠ 0 :=
  ordinaryHypergeometricSeries_odd_dim_ne_zero hd
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) n

/-! ### 2. Boundary Value Identification and Topological-Charge Cutoff Scaling -/

/-- Exact integral representation of `firstSubmodelImplicitNe d s θ` on `[0, π]` for `1 ≤ d`
and `s < d`. -/
theorem firstSubmodelImplicitNe_eq_integral_Icc {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hsd : s < d)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    firstSubmodelImplicitNe d s θ =
      (1 / 2) * ∫ t in (0 : ℝ)..(Real.sin (θ / 2) ^ 2),
        t ^ (((d : ℝ) - s) / 2 - 1) * (1 - t) ^ ((d : ℝ) / 2 - 1) := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
  · have hds2 : 0 < ((d : ℝ) - s) / 2 := by linarith
    have hd2 : 0 < (d : ℝ) / 2 := by positivity
    have hint : ∫ t in (0 : ℝ)..(Real.sin (Real.pi / 2) ^ 2),
        t ^ (((d : ℝ) - s) / 2 - 1) * (1 - t) ^ ((d : ℝ) / 2 - 1) =
        ProbabilityTheory.beta (((d : ℝ) - s) / 2) ((d : ℝ) / 2) := by
      rw [Real.sin_pi_div_two, one_pow]
      exact TauCeti.integral_rpow_mul_one_sub_rpow hds2 hd2
    have hgauss := (Real.hasSum_ordinaryHypergeometricCoefficient_of_pos
      hds2 (by linarith : ((d : ℝ) - s) / 2 < (2 + (d : ℝ) - s) / 2)
      (by linarith : 0 < (2 + (d : ℝ) - s) / 2 - ((d : ℝ) - s) / 2 - (1 - (d : ℝ) / 2))).tsum_eq
    have h2F1 : ordinaryHypergeometric (1 - (d : ℝ) / 2) (((d : ℝ) - s) / 2)
        ((2 + (d : ℝ) - s) / 2) 1 =
        Real.Gamma ((2 + (d : ℝ) - s) / 2) * Real.Gamma ((d : ℝ) / 2) /
          Real.Gamma ((d : ℝ) - s / 2) := by
      rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_tsum]; dsimp only
      simp only [one_pow, smul_eq_mul, mul_one]
      rw [hgauss, show (2 + (d : ℝ) - s) / 2 - ((d : ℝ) - s) / 2 - (1 - (d : ℝ) / 2) =
          (d : ℝ) / 2 by ring,
        show (2 + (d : ℝ) - s) / 2 - ((d : ℝ) - s) / 2 = 1 by ring,
        show (2 + (d : ℝ) - s) / 2 - (1 - (d : ℝ) / 2) = (d : ℝ) - s / 2 by ring,
        Real.Gamma_one, one_mul]
    have hGne : Real.Gamma ((d : ℝ) - s / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hu_eq : ((d : ℝ) - s) / 2 + 1 = (2 + (d : ℝ) - s) / 2 := by ring
    have hsum : ((d : ℝ) - s) / 2 + (d : ℝ) / 2 = (d : ℝ) - s / 2 := by ring
    rw [hint, ProbabilityTheory.beta, hsum, firstSubmodelImplicitNe_apply, Real.sin_pi_div_two,
      one_pow, Real.one_rpow, h2F1, ← hu_eq, Real.Gamma_add_one hds2.ne']
    field_simp [sub_ne_zero.mpr hsd.ne, hGne]
  · exact firstSubmodelImplicitNe_eq_integral hsd hθ.1 hθpi

/-- Continuity of `firstSubmodelImplicitNe d s` on `[0, π]` for `1 ≤ d` and `s < d`. -/
theorem continuousOn_firstSubmodelImplicitNe_of_lt {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hsd : s < d) :
    ContinuousOn (firstSubmodelImplicitNe d s) (Set.Icc 0 Real.pi) := by
  have hds2 : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hd2 : 0 < (d : ℝ) / 2 := by positivity
  let g : ℝ → ℝ := fun t ↦ t ^ (((d : ℝ) - s) / 2 - 1) * (1 - t) ^ ((d : ℝ) / 2 - 1)
  have hg_int : IntervalIntegrable g volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hds2 hd2 (by simp) (by simp)
  have hprim : ContinuousOn (fun u : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..u, g t) (Set.Icc 0 1) := by
    refine continuousOn_const.mul ?_
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hsin_cont : ContinuousOn (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (Set.Icc 0 Real.pi) :=
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2).continuousOn
  have hmaps : Set.MapsTo (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (Set.Icc 0 Real.pi) (Set.Icc 0 1) :=
    fun θ _ ↦ ⟨sq_nonneg _, Real.sin_sq_le_one (θ / 2)⟩
  refine (hprim.comp hsin_cont hmaps).congr fun θ hθ ↦ ?_
  exact firstSubmodelImplicitNe_eq_integral_Icc hd hsd hθ

/-- On the Skyrmion branch (`σ = -1`) in the compacton regime `s < d`, if a solution `ξ` on
`(0, R)` has limits `ξ(0⁺) = π` and `ξ(R⁻) = 0`, then `R = firstSubmodelCutoffRadius d γ₀ γd s`.
-/
theorem firstSubmodel_cutoff_eq_cutoffRadius_of_tendsto {d : ℕ} {s γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ioo 0 R))
    (hξ_range : ∀ r ∈ Set.Ioo 0 R, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r)
    (hξ0 : Tendsto ξ (𝓝[>] 0) (𝓝 Real.pi)) (hξR : Tendsto ξ (𝓝[<] R) (𝓝 0)) :
    R = firstSubmodelCutoffRadius d γ₀ γd s := by
  obtain ⟨_, c_d, hc_d⟩ := firstSubmodelImplicitNe_const_of_bogomolnyiPm_of_lt
    (σ := -1) hd hsd hγ₀ hγd hξ_diff hξ_range hbog
  let K : ℝ := Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    hγ₀) (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hd)) hγd))
  have hconst_mem : ∀ r ∈ Set.Ioo 0 R, firstSubmodelImplicitNe d s (ξ r) + K * (r / 2) ^ d = c_d :=
    fun r hr ↦ by simpa only [K, neg_mul, one_mul, sub_neg_eq_add] using hc_d r hr
  have hcont_imp := continuousOn_firstSubmodelImplicitNe_of_lt hd hsd
  have hlim0_imp : Tendsto (fun r ↦ firstSubmodelImplicitNe d s (ξ r)) (𝓝[>] 0)
      (𝓝 (firstSubmodelImplicitNe d s Real.pi)) :=
    (hcont_imp Real.pi (right_mem_Icc.mpr Real.pi_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hξ0
        (eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦
          ⟨(hξ_range r hr).1.le, (hξ_range r hr).2.le⟩))
  have hlim0_rad : Tendsto (fun r : ℝ ↦ K * (r / 2) ^ d) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ K * (r / 2) ^ d) 0 :=
      (((continuous_id.div_const 2).pow d).const_mul K).continuousAt
    simpa only [zero_div, zero_pow (by omega : d ≠ 0), mul_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hc_d_eq_pi : firstSubmodelImplicitNe d s Real.pi = c_d := tendsto_nhds_unique
    (by simpa only [add_zero] using hlim0_imp.add hlim0_rad)
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦
      (hconst_mem r hr).symm))
  have hlimR_imp : Tendsto (fun r ↦ firstSubmodelImplicitNe d s (ξ r)) (𝓝[<] R)
      (𝓝 (firstSubmodelImplicitNe d s 0)) :=
    (hcont_imp 0 (left_mem_Icc.mpr Real.pi_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hξR
        (eventually_of_mem (Ioo_mem_nhdsLT hR) fun r hr ↦
          ⟨(hξ_range r hr).1.le, (hξ_range r hr).2.le⟩))
  have himp0 : firstSubmodelImplicitNe d s 0 = 0 := by
    rw [firstSubmodelImplicitNe_apply, zero_div, Real.sin_zero,
      Real.zero_rpow (sub_ne_zero.mpr hsd.ne'), zero_div, zero_mul]
  have hlimR_rad : Tendsto (fun r : ℝ ↦ K * (r / 2) ^ d) (𝓝[<] R) (𝓝 (K * (R / 2) ^ d)) :=
    (((continuous_id.div_const 2).pow d).const_mul K).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hc_d_eq_R : K * (R / 2) ^ d = c_d := tendsto_nhds_unique
    (by simpa only [himp0, zero_add] using hlimR_imp.add hlimR_rad)
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT hR) fun r hr ↦
      (hconst_mem r hr).symm))
  have hpow : (R / 2) ^ d = (firstSubmodelCutoffRadius d γ₀ γd s / 2) ^ d := by
    refine mul_left_cancel₀ hK_pos.ne' ?_
    rw [hc_d_eq_R, ← hc_d_eq_pi, firstSubmodelImplicitNe_pi_eq_cutoff hd hsd hγ₀ hγd]
  have hR_cut_pos := firstSubmodelCutoffRadius_pos hd hsd hγ₀ hγd
  linarith [(pow_left_inj₀ (by positivity) (by positivity) (by omega : d ≠ 0)).mp hpow]

/-- Boundary-value form of `firstSubmodel_cutoff_eq_cutoffRadius_of_tendsto` for solutions
continuous on `[0, R]` with `ξ 0 = π` and `ξ R = 0`. -/
theorem firstSubmodel_cutoff_eq_cutoffRadius {d : ℕ} {s γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_cont : ContinuousOn ξ (Set.Icc 0 R))
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ioo 0 R))
    (hξ_range : ∀ r ∈ Set.Ioo 0 R, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r)
    (hξ0 : ξ 0 = Real.pi) (hξR : ξ R = 0) :
    R = firstSubmodelCutoffRadius d γ₀ γd s := by
  have hlim0 : Tendsto ξ (𝓝[>] 0) (𝓝 Real.pi) := by
    rw [← hξ0]
    exact (hξ_cont 0 (left_mem_Icc.mpr hR.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hR) fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)))
  have hlimR : Tendsto ξ (𝓝[<] R) (𝓝 0) := by
    rw [← hξR]
    exact (hξ_cont R (right_mem_Icc.mpr hR.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hR) fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)))
  exact firstSubmodel_cutoff_eq_cutoffRadius_of_tendsto
    hd hsd hγ₀ hγd hR hξ_diff hξ_range hbog hlim0 hlimR

/-- Topological-charge scaling `r_cut-off ∝ B^(1/d)`: rescaling a unit-charge solution `ξ₁` with
cutoff `R` via `ξ_B(r) = ξ₁(r / B^(1/d))` produces a charge-`B` Bogomolnyi solution reaching `0`
at `B^(1/d) * R` (and hence at `B^(1/d) * firstSubmodelCutoffRadius d γ₀ γd s` when `s < d`). -/
theorem firstSubmodel_rescaled_solution_cutoff {σ : ℝ} {d : ℕ} {B γ₀ γd s R : ℝ} {ξ₁ : ℝ → ℝ}
    (hB : 0 < B) (hd : 1 ≤ d) :
    let ξ_B : ℝ → ℝ := fun r ↦ ξ₁ (r / B ^ (1 / (d : ℝ)))
    (∀ r : ℝ, IsFirstSubmodelBogomolnyiPm σ d B γ₀ γd s ξ_B r ↔
        IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd s ξ₁ (r / B ^ (1 / (d : ℝ)))) ∧
      (ξ₁ R = 0 → ξ_B (B ^ (1 / (d : ℝ)) * R) = 0) := by
  intro ξ_B
  have hc_pos : 0 < B ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hB _
  refine ⟨fun r ↦ ?_, fun hR0 ↦ ?_⟩
  · have hcomp : (fun ρ : ℝ ↦ ξ_B (B ^ (1 / (d : ℝ)) * ρ)) = ξ₁ := by
      ext ρ; dsimp only [ξ_B]; rw [mul_div_cancel_left₀ _ hc_pos.ne']
    have harg : B ^ (-(1 / (d : ℝ))) * r = r / B ^ (1 / (d : ℝ)) := by
      rw [Real.rpow_neg hB.le, inv_mul_eq_div]
    simpa only [hcomp, harg] using
      firstSubmodelBogomolnyiPm_rescaling (σ := σ) (ξ := ξ_B) (r := r) hB hd
  · dsimp only [ξ_B]; rwa [mul_div_cancel_left₀ _ hc_pos.ne']

/-- Full charge-`B` compacton cutoff scaling: if `ξ₁` is a unit-charge compacton on `(0, R)` with
`ξ₁ 0 = π` and `ξ₁ R = 0` for `s < d`, then `R = firstSubmodelCutoffRadius d γ₀ γd s` and the
rescaled field `ξ_B(r) = ξ₁(r / B^(1/d))` solves the charge-`B` Bogomolnyi equation on
`(0, B^(1/d) * R)` and hits `0` at `B^(1/d) * firstSubmodelCutoffRadius d γ₀ γd s`. -/
theorem firstSubmodel_charge_cutoff_scaling {d : ℕ} {B γ₀ γd s R : ℝ} {ξ₁ : ℝ → ℝ}
    (hB : 0 < B) (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_cont : ContinuousOn ξ₁ (Set.Icc 0 R))
    (hξ_diff : DifferentiableOn ℝ ξ₁ (Set.Ioo 0 R))
    (hξ_range : ∀ r ∈ Set.Ioo 0 R, ξ₁ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ₁ r)
    (hξ0 : ξ₁ 0 = Real.pi) (hξR : ξ₁ R = 0) :
    let ξ_B : ℝ → ℝ := fun r ↦ ξ₁ (r / B ^ (1 / (d : ℝ)))
    R = firstSubmodelCutoffRadius d γ₀ γd s ∧
      ξ_B (B ^ (1 / (d : ℝ)) * firstSubmodelCutoffRadius d γ₀ γd s) = 0 ∧
      ∀ r ∈ Set.Ioo 0 (B ^ (1 / (d : ℝ)) * R),
        IsFirstSubmodelBogomolnyiPm (-1) d B γ₀ γd s ξ_B r := by
  intro ξ_B
  have hR_eq := firstSubmodel_cutoff_eq_cutoffRadius hd hsd hγ₀ hγd hR hξ_cont hξ_diff hξ_range
    hbog hξ0 hξR
  have hc_pos : 0 < B ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hB _
  obtain ⟨hresc, hzero⟩ := firstSubmodel_rescaled_solution_cutoff (σ := -1) (R := R) hB hd
  refine ⟨hR_eq, by rw [← hR_eq]; exact hzero hξR, fun r hr ↦ ?_⟩
  rw [hresc r]
  exact hbog (r / B ^ (1 / (d : ℝ)))
    ⟨div_pos hr.1 hc_pos, (div_lt_iff₀ hc_pos).mpr (by simpa only [mul_comm] using hr.2)⟩

/-! ### 3. Infinite Cutoff (`r_cut-off = ∞`) for `s ≥ d` -/

/-- Divergence of the radial phase integral as `θ → 0⁺` for all `s ≥ d` (`1 ≤ d`), without any
hypergeometric pole exclusions. -/
theorem tendsto_integral_firstSubmodel_atTop_of_le {d : ℕ} {s : ℝ} (hd : 1 ≤ d)
    (hds : (d : ℝ) ≤ s) :
    Tendsto
      (fun ε : ℝ ↦ ∫ θ in ε..(Real.pi / 2),
        Real.sin θ ^ (d - 1) / ((2 : ℝ) ^ d * Real.sin (θ / 2) ^ s))
      (𝓝[>] 0) atTop := by
  let f : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (d - 1) / ((2 : ℝ) ^ d * Real.sin (θ / 2) ^ s)
  let C : ℝ := (2 / Real.pi) ^ (d - 1) / ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ s)
  have hC_pos : 0 < C := by positivity
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.cast_pos.mpr hd) hds
  have hpi2_gt_one : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hf_cont : ContinuousOn f (Set.Ioo 0 Real.pi) :=
    (Real.continuous_sin.pow (d - 1)).continuousOn.div
      (continuousOn_const.mul ((Real.continuous_sin.comp
        (continuous_id.div_const 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr hs_pos.le))
      fun θ hθ ↦ (mul_pos (pow_pos (by norm_num) d) (Real.rpow_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
        s)).ne'
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (Tendsto.const_mul_atTop hC_pos (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε_pi2 : ε < Real.pi / 2 := hε.2.trans hpi2_gt_one
  have hf_int : IntervalIntegrable f volume ε (Real.pi / 2) :=
    (hf_cont.mono fun θ hθ ↦ by
      rw [Set.uIcc_of_le hε_pi2.le] at hθ
      exact ⟨hε.1.trans_le hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩).intervalIntegrable
  have h1_mem : (1 : ℝ) ∈ Set.uIcc ε (Real.pi / 2) := by
    rw [uIcc_of_le hε_pi2.le]; exact ⟨hε.2.le, hpi2_gt_one.le⟩
  have hf_int1 := hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc h1_mem)
  have hf_int2 := hf_int.mono_set (uIcc_subset_uIcc h1_mem right_mem_uIcc)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2).symm
  have htail_nonneg : 0 ≤ ∫ θ in 1..(Real.pi / 2), f θ :=
    intervalIntegral.integral_nonneg hpi2_gt_one.le fun θ hθ ↦ div_nonneg (pow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
      _) (mul_nonneg (pow_nonneg (by norm_num) _) (Real.rpow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
      _))
  have hlow_int : C * (-Real.log ε) ≤ ∫ θ in ε..1, f θ := by
    have hinv_int : IntervalIntegrable (fun θ : ℝ ↦ C * θ⁻¹) volume ε 1 :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun θ hθ ↦ by
        rw [uIcc_of_le hε.2.le] at hθ; exact (hε.1.trans_le hθ.1).ne')).intervalIntegrable
    rw [show C * (-Real.log ε) = ∫ θ in ε..1, C * θ⁻¹ by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε.1 zero_lt_one,
        one_div, Real.log_inv]]
    refine intervalIntegral.integral_mono_on hε.2.le hinv_int hf_int1 fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := hε.1.trans_le hθ.1
    have hsin2_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, hpi2_gt_one])
    have hnum : ((2 / Real.pi) * θ) ^ (d - 1) ≤ Real.sin θ ^ (d - 1) := pow_le_pow_left₀
      (by positivity) (Real.mul_le_sin hθ_pos.le (hθ.2.trans hpi2_gt_one.le)) _
    have hden : (2 : ℝ) ^ d * Real.sin (θ / 2) ^ s ≤ (2 : ℝ) ^ d * (θ / 2) ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsin2_pos.le (Real.sin_le (by linarith))
        hs_pos.le) (by positivity)
    have hdiv_ge : ((2 / Real.pi) * θ) ^ (d - 1) / ((2 : ℝ) ^ d * (θ / 2) ^ s) ≤ f θ :=
      div_le_div₀ (le_trans (by positivity) hnum) hnum
        (mul_pos (by positivity) (Real.rpow_pos_of_pos hsin2_pos _)) hden
    have hrpow_le : θ ^ (-1 : ℝ) ≤ θ ^ ((d : ℝ) - 1 - s) :=
      Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ.2 (by linarith)
    have hC_alg : C * θ ^ ((d : ℝ) - 1 - s) =
        ((2 / Real.pi) * θ) ^ (d - 1) / ((2 : ℝ) ^ d * (θ / 2) ^ s) := by
      dsimp only [C]
      rw [mul_pow, div_eq_mul_inv (θ : ℝ) 2, Real.mul_rpow hθ_pos.le (by norm_num),
        ← Real.rpow_natCast θ (d - 1), Nat.cast_sub hd, Nat.cast_one,
        Real.rpow_sub hθ_pos, Real.rpow_sub hθ_pos, Real.rpow_one,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      field_simp [hθ_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s).ne',
        (Real.rpow_pos_of_pos hθ_pos s).ne', (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))]
    calc
      C * θ⁻¹ = C * θ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ ≤ C * θ ^ ((d : ℝ) - 1 - s) := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
      _ ≤ f θ := hC_alg ▸ hdiv_ge
  dsimp only [Function.comp_def]; linarith

/-- For `s ≥ d` (`1 ≤ d`), no unit-charge Skyrmion solution (`σ = -1`) on `[r₀, R)` with
values in `(0, π)` can reach `0` at any finite radius `R > r₀ > 0` (`r_cut-off = ∞`). -/
theorem not_tendsto_zero_of_bogomolnyiPm_of_le {d : ℕ} {s γ₀ γd r₀ R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hds : (d : ℝ) ≤ s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hξ : DifferentiableOn ℝ ξ (Set.Ico r₀ R))
    (hξ_range : ∀ r ∈ Set.Ico r₀ R, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ico r₀ R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r) :
    ¬ Tendsto ξ (𝓝[<] R) (𝓝 0) := by
  intro hlim
  let f : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (d - 1) / ((2 : ℝ) ^ d * Real.sin (θ / 2) ^ s)
  let K : ℝ := Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd))
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.cast_pos.mpr hd) hds
  have hf_cont : ContinuousOn f (Set.Ioo 0 Real.pi) :=
    (Real.continuous_sin.pow (d - 1)).continuousOn.div
      (continuousOn_const.mul ((Real.continuous_sin.comp
        (continuous_id.div_const 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr hs_pos.le))
      fun θ hθ ↦ (mul_pos (pow_pos (by norm_num) d) (Real.rpow_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
        s)).ne'
  have hF_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun x : ℝ ↦ ∫ u in x..(Real.pi / 2), f u) (-f θ) θ := fun θ hθ ↦ by
    have hsub : Set.uIcc θ (Real.pi / 2) ⊆ Set.Ioo 0 Real.pi := fun u hu ↦ by
      rcases le_total θ (Real.pi / 2) with hle | hge
      · rw [uIcc_of_le hle] at hu
        exact ⟨hθ.1.trans_le hu.1, hu.2.trans_lt (by linarith [Real.pi_pos])⟩
      · rw [uIcc_of_ge hge] at hu; exact ⟨(by positivity : (0 : ℝ) < Real.pi / 2).trans_le hu.1,
          hu.2.trans_lt hθ.2⟩
    exact intervalIntegral.integral_hasDerivAt_left (hf_cont.mono hsub).intervalIntegrable
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo θ hθ)
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hθ))
  have hξ_Ioo : ∀ r ∈ Set.Ioo r₀ R, ξ r ∈ Set.Ioo 0 Real.pi := fun r hr ↦ hξ_range r ⟨hr.1.le, hr.2⟩
  have hode : ∀ r ∈ Set.Ioo r₀ R,
      f (ξ r) * deriv ξ r = -(K * ((d : ℝ) * (r / 2) ^ (d - 1) * (1 / 2))) := by
    intro r hr
    have hsin2_pos : 0 < Real.sin (ξ r / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hξ_Ioo r hr).1])
        (by linarith [(hξ_Ioo r hr).2, Real.pi_pos])
    have hsin_pos : 0 < Real.sin (ξ r) :=
      Real.sin_pos_of_pos_of_lt_pi (hξ_Ioo r hr).1 (hξ_Ioo r hr).2
    have hbog_r := hbog r ⟨hr.1.le, hr.2⟩
    rw [isFirstSubmodelBogomolnyiPm_iff, one_mul,
      (pionMassPotential_eq_two_pow_mul_sin_rpow s (ξ r) hsin2_pos.le).2] at hbog_r
    have hbog_eq : (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r =
        -(Real.sqrt (γ₀ / γd) * ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s)) := by linarith
    have hderiv_ξ : deriv ξ r = -(Real.sqrt (γ₀ / γd) *
        ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s)) * (r / Real.sin (ξ r)) ^ (d - 1) := by
      calc
        deriv ξ r = ((Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) *
            (r / Real.sin (ξ r)) ^ (d - 1) := by
          rw [div_pow, div_pow]; field_simp [hsin_pos.ne', (hr₀.trans hr.1).ne']
        _ = _ := by rw [hbog_eq]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsqrt_const : K * (d : ℝ) = (2 : ℝ) ^ (s / 2) * Real.sqrt (γ₀ / γd) := by
      have h2s : Real.sqrt ((2 : ℝ) ^ s) = (2 : ℝ) ^ (s / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), show s * (1 / 2) = s / 2 by ring]
      dsimp only [K]
      rw [show (2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd) = ((2 : ℝ) ^ s * (γ₀ / γd)) / (d : ℝ) ^ 2 by
          ring, Real.sqrt_div (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (div_nonneg hγ₀.le hγd.le)) ((d : ℝ) ^ 2), Real.sqrt_sq hd_pos.le,
        div_mul_cancel₀ _ hd_pos.ne', Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _), h2s]
    have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hrad_simp : K * ((d : ℝ) * (r / 2) ^ (d - 1) * (1 / 2)) =
        (2 : ℝ) ^ (s / 2) * Real.sqrt (γ₀ / γd) * r ^ (d - 1) / (2 : ℝ) ^ d := by
      rw [div_pow, hd_eq]
      linear_combination (r ^ (d - 1) / ((2 : ℝ) ^ (d - 1) * 2)) * hsqrt_const
    dsimp only [f]; rw [hderiv_ξ, hrad_simp, div_pow]
    field_simp [(pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)),
      (Real.rpow_pos_of_pos hsin2_pos _).ne', hsin_pos.ne']
  have hconst_deriv : ∀ r ∈ Set.Ioo r₀ R,
      HasDerivAt (fun t : ℝ ↦ (∫ u in (ξ t)..(Real.pi / 2), f u) - K * (t / 2) ^ d) 0 r := by
    intro r hr
    have h1 := (hF_deriv (ξ r) (hξ_Ioo r hr)).comp r (hξ.differentiableAt
      (mem_nhds_iff.mpr ⟨Set.Ioo r₀ R, Ioo_subset_Ico_self, isOpen_Ioo, hr⟩)).hasDerivAt
    have h2 := (((hasDerivAt_id r).div_const 2).pow d).const_mul K
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]; rw [neg_mul, hode r hr]; ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hconst_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hconst_deriv r hr).deriv)
  have hRHS_lim : Tendsto (fun r : ℝ ↦ c + K * (r / 2) ^ d) (𝓝[<] R)
      (𝓝 (c + K * (R / 2) ^ d)) :=
    (tendsto_const_nhds.add ((((continuous_id.div_const 2).pow d).const_mul K).continuousAt
      )).mono_left nhdsWithin_le_nhds
  have hLHS_lim : Tendsto (fun r : ℝ ↦ ∫ u in (ξ r)..(Real.pi / 2), f u) (𝓝[<] R) atTop :=
    (tendsto_integral_firstSubmodel_atTop_of_le hd hds).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (eventually_of_mem (Ioo_mem_nhdsLT hR) fun r hr ↦ (hξ_Ioo r hr).1))
  exact not_tendsto_nhds_of_tendsto_atTop hLHS_lim _ (hRHS_lim.congr'
    (eventually_of_mem (Ioo_mem_nhdsLT hR) fun r hr ↦ by linarith [hc r hr]))

/-! ### 4. Asymptotic Profile, Tail Decay, and Total Energy Finiteness -/

/-- Large-radius asymptotic Skyrmion profile for `s > d`. -/
noncomputable def firstSubmodelAsymptoticProfile (d : ℕ) (γ₀ γd s r : ℝ) : ℝ :=
  ((2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * ((d : ℝ) / (s - (d : ℝ)))) ^
      (1 / (s - (d : ℝ))) *
    r ^ (-(d : ℝ) / (s - (d : ℝ)))

@[simp]
theorem firstSubmodelAsymptoticProfile_apply (d : ℕ) (γ₀ γd s r : ℝ) :
    firstSubmodelAsymptoticProfile d γ₀ γd s r =
      ((2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * ((d : ℝ) / (s - (d : ℝ)))) ^
          (1 / (s - (d : ℝ))) *
        r ^ (-(d : ℝ) / (s - (d : ℝ))) := by
  rfl

/-- Large-radius asymptotic energy density for `s > d`. -/
noncomputable def firstSubmodelAsymptoticEnergyDensity (d : ℕ) (γ₀ γd s r : ℝ) : ℝ :=
  (2 * γ₀ / (2 : ℝ) ^ s) * firstSubmodelAsymptoticProfile d γ₀ γd s r ^ (2 * s)

@[simp]
theorem firstSubmodelAsymptoticEnergyDensity_apply (d : ℕ) (γ₀ γd s r : ℝ) :
    firstSubmodelAsymptoticEnergyDensity d γ₀ γd s r =
      (2 * γ₀ / (2 : ℝ) ^ s) * firstSubmodelAsymptoticProfile d γ₀ γd s r ^ (2 * s) := by
  rfl

/-- Exact algebraic form of `firstSubmodelAsymptoticEnergyDensity` matching eq. (21) of the paper.
-/
theorem firstSubmodelAsymptoticEnergyDensity_eq {d : ℕ} {γ₀ γd s r : ℝ}
    (hsd : (d : ℝ) < s) (hr : 0 ≤ r) :
    firstSubmodelAsymptoticEnergyDensity d γ₀ γd s r =
      (2 * γ₀ / (2 : ℝ) ^ s) *
        ((2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * (d : ℝ) / (s - (d : ℝ))) ^
          (2 * s / (s - (d : ℝ))) *
        r ^ (-(2 * s * (d : ℝ) / (s - (d : ℝ)))) := by
  have hsd_pos : 0 < s - (d : ℝ) := sub_pos.mpr hsd
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA_nn : 0 ≤ (2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * ((d : ℝ) / (s - (d : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _))
      (div_nonneg hd_nn hsd_pos.le)
  have hr_nn : 0 ≤ r ^ (-(d : ℝ) / (s - (d : ℝ))) := Real.rpow_nonneg hr _
  rw [firstSubmodelAsymptoticEnergyDensity_apply, firstSubmodelAsymptoticProfile_apply,
    Real.mul_rpow (Real.rpow_nonneg hA_nn _) hr_nn, ← Real.rpow_mul hA_nn, ← Real.rpow_mul hr,
    mul_div_assoc ((2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀))]
  have hexp1 : (1 / (s - (d : ℝ))) * (2 * s) = 2 * s / (s - (d : ℝ)) := by ring
  have hexp2 : (-(d : ℝ) / (s - (d : ℝ))) * (2 * s) = -(2 * s * (d : ℝ) / (s - (d : ℝ))) := by
    ring
  rw [hexp1, hexp2]; ring

/-- `firstSubmodelAsymptoticProfile` satisfies the asymptotic radial ODE for `r > 0` and `s > d`.
-/
theorem firstSubmodelAsymptoticProfile_solves_ode {d : ℕ} {γ₀ γd s r : ℝ}
    (hd : 1 ≤ d) (hsd : (d : ℝ) < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hr : 0 < r) :
    firstSubmodelAsymptoticProfile d γ₀ γd s r ^ (d - 1) *
        deriv (firstSubmodelAsymptoticProfile d γ₀ γd s) r =
      -Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (-(s / 2)) *
        firstSubmodelAsymptoticProfile d γ₀ γd s r ^ s * r ^ (d - 1) := by
  have hsd_pos : 0 < s - (d : ℝ) := sub_pos.mpr hsd
  have hA_pos : 0 < (2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * ((d : ℝ) / (s - (d : ℝ))) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr (div_pos hγd hγ₀)))
      (div_pos (Nat.cast_pos.mpr hd) hsd_pos)
  set A : ℝ := (2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * ((d : ℝ) / (s - (d : ℝ)))
  set C : ℝ := A ^ (1 / (s - (d : ℝ)))
  set α : ℝ := (d : ℝ) / (s - (d : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hA_pos _
  have hderiv : deriv (firstSubmodelAsymptoticProfile d γ₀ γd s) r = C * (-α * r ^ (-α - 1)) := by
    have hfun : firstSubmodelAsymptoticProfile d γ₀ γd s = fun t : ℝ ↦ C * t ^ (-α) := by
      ext t; rw [firstSubmodelAsymptoticProfile_apply]; congr 2; ring
    rw [hfun, ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul C).deriv]
  have hCd_eq : C ^ (s - (d : ℝ)) = A := by
    dsimp only [C]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hsd_pos.ne', Real.rpow_one]
  have hCs : C ^ s = C ^ (d : ℝ) * A := by
    rw [show s = (d : ℝ) + (s - (d : ℝ)) by ring, Real.rpow_add hC_pos, hCd_eq]
  have hCd_mul : C ^ (d - 1) * C = C ^ (d : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd, Real.rpow_natCast]
  have hprof_eq : firstSubmodelAsymptoticProfile d γ₀ γd s r = C * r ^ (-α) := by
    rw [firstSubmodelAsymptoticProfile_apply]; congr 2; ring
  have hr_lhs : (r ^ (-α)) ^ (d - 1) * r ^ (-α - 1) = r ^ (-α * (d : ℝ) - 1) := by
    rw [← Real.rpow_natCast (r ^ (-α)) (d - 1), ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1; rw [Nat.cast_sub hd, Nat.cast_one]; ring
  have hr_rhs : (r ^ (-α)) ^ s * r ^ (d - 1) = r ^ (-α * (d : ℝ) - 1) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr]
    congr 1; rw [Nat.cast_sub hd, Nat.cast_one]; dsimp only [α]; field_simp [hsd_pos.ne']; ring
  have hsqrt_inv : Real.sqrt (γ₀ / γd) * Real.sqrt (γd / γ₀) = 1 := by
    rw [← Real.sqrt_mul (div_pos hγ₀ hγd).le,
      show (γ₀ / γd) * (γd / γ₀) = 1 by field_simp [hγ₀.ne', hγd.ne'], Real.sqrt_one]
  have h2pow : (2 : ℝ) ^ (-(s / 2)) * (2 : ℝ) ^ (s / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hcoef_eq : Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (-(s / 2)) * A = α := by
    calc
      Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (-(s / 2)) * A =
          (Real.sqrt (γ₀ / γd) * Real.sqrt (γd / γ₀)) *
            ((2 : ℝ) ^ (-(s / 2)) * (2 : ℝ) ^ (s / 2)) * ((d : ℝ) / (s - (d : ℝ))) := by
        dsimp only [A]; ring
      _ = α := by rw [hsqrt_inv, h2pow, one_mul, one_mul]
  rw [hderiv, hprof_eq, mul_pow, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hr.le _)]
  calc
    C ^ (d - 1) * (r ^ (-α)) ^ (d - 1) * (C * (-α * r ^ (-α - 1))) =
        -(α * (C ^ (d - 1) * C)) * ((r ^ (-α)) ^ (d - 1) * r ^ (-α - 1)) := by ring
    _ = -(Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (-(s / 2)) * A * C ^ (d : ℝ)) *
          r ^ (-α * (d : ℝ) - 1) := by rw [hCd_mul, hr_lhs, hcoef_eq]
    _ = -Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (-(s / 2)) * (C ^ s * (r ^ (-α)) ^ s) *
          r ^ (d - 1) := by
      rw [hCs, mul_assoc (-Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (-(s / 2))) _ (r ^ (d - 1)),
        mul_assoc (C ^ (d : ℝ) * A) _ (r ^ (d - 1)), hr_rhs]; ring

/-- Integrability on `[R, ∞)` of `r ^ (d - 1) * firstSubmodelAsymptoticEnergyDensity d γ₀ γd s r`
for `1 ≤ d`, `d < s`, `0 < R`. -/
theorem integrableOn_firstSubmodelAsymptoticEnergyDensity {d : ℕ} {γ₀ γd s R : ℝ}
    (hd : 1 ≤ d) (hsd : (d : ℝ) < s) (hR : 0 < R) :
    IntegrableOn
      (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelAsymptoticEnergyDensity d γ₀ γd s r)
      (Set.Ici R) volume := by
  have hsd_pos : 0 < s - (d : ℝ) := sub_pos.mpr hsd
  have hexp : (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) < -1 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hs_pos : 0 < s := hd_pos.trans hsd
    have hpos : 0 < (d : ℝ) * (s + (d : ℝ)) / (s - (d : ℝ)) := by positivity
    linarith [show (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) =
      -1 - (d : ℝ) * (s + (d : ℝ)) / (s - (d : ℝ)) by field_simp [hsd_pos.ne']; ring]
  let K : ℝ := (2 * γ₀ / (2 : ℝ) ^ s) *
    ((2 : ℝ) ^ (s / 2) * Real.sqrt (γd / γ₀) * (d : ℝ) / (s - (d : ℝ))) ^
      (2 * s / (s - (d : ℝ)))
  have hint : IntegrableOn
      (fun r : ℝ ↦ K * r ^ ((d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ))))
      (Set.Ici R) volume :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hexp hR)).const_mul K
  refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ici
  dsimp only
  have hr_pos : 0 < r := hR.trans_le hr
  rw [firstSubmodelAsymptoticEnergyDensity_eq hsd hr_pos.le,
    ← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one,
    show (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) =
      ((d : ℝ) - 1) + -(2 * s * (d : ℝ) / (s - (d : ℝ))) by ring, Real.rpow_add hr_pos]
  dsimp only [K]; ring

/-- Core ODE lower bound along unit-charge Skyrmion solutions taking values in `(0, π / 2]`. -/
private lemma bogomolnyiPm_skyrmion_ode_ineq {d : ℕ} {s γ₀ γd r : ℝ} {ξ : ℝ → ℝ}
    (hs : 0 < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hr : 0 < r)
    (hξ_mem : ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r) :
    Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (s / 2) * Real.pi ^ (-s) * r ^ (d - 1) * ξ r ^ s ≤
      ξ r ^ (d - 1) * (-deriv ξ r) := by
  have hξr_pos : 0 < ξ r := hξ_mem.1
  have hsin_pos : 0 < Real.sin (ξ r) :=
    Real.sin_pos_of_pos_of_lt_pi hξr_pos (hξ_mem.2.trans_lt (by linarith [Real.pi_pos]))
  have hsin2_pos : 0 < Real.sin (ξ r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hξ_mem.2, Real.pi_pos])
  rw [isFirstSubmodelBogomolnyiPm_iff, one_mul,
    (pionMassPotential_eq_two_pow_mul_sin_rpow s (ξ r) hsin2_pos.le).2] at hbog
  have hneg_eq : (Real.sin (ξ r) / r) ^ (d - 1) * (-deriv ξ r) =
      Real.sqrt (γ₀ / γd) * ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s) := by linarith
  have hderiv_neg : 0 < -deriv ξ r := by
    have hfac_pos : 0 < (Real.sin (ξ r) / r) ^ (d - 1) := pow_pos (div_pos hsin_pos hr) _
    have hrhs_pos : 0 < Real.sqrt (γ₀ / γd) * ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hγ₀ hγd))
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hsin2_pos _))
    nlinarith
  have hlhs_le : Real.sqrt (γ₀ / γd) * ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s) ≤
      (ξ r / r) ^ (d - 1) * (-deriv ξ r) := by
    rw [← hneg_eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hsin_pos.le hr.le)
      (div_le_div_of_nonneg_right (Real.sin_le hξr_pos.le) hr.le) _) hderiv_neg.le
  have hsin2_rpow : Real.pi ^ (-s) * ξ r ^ s ≤ Real.sin (ξ r / 2) ^ s := by
    have h1 : (ξ r / Real.pi) ^ s ≤ Real.sin (ξ r / 2) ^ s := Real.rpow_le_rpow
      (div_nonneg hξr_pos.le Real.pi_pos.le)
      (by simpa [show (2 / Real.pi) * (ξ r / 2) = ξ r / Real.pi by ring] using
        Real.mul_le_sin (x := ξ r / 2) (by linarith) (by linarith [hξ_mem.2, Real.pi_pos])) hs.le
    rwa [div_eq_mul_inv, Real.mul_rpow hξr_pos.le (inv_nonneg.mpr Real.pi_pos.le),
      Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
      mul_comm _ (Real.pi ^ (-s))] at h1
  have hineq1 : Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (s / 2) * Real.pi ^ (-s) * ξ r ^ s ≤
      (ξ r / r) ^ (d - 1) * (-deriv ξ r) := le_trans (by
    rw [mul_assoc (Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (s / 2)), mul_assoc (Real.sqrt (γ₀ / γd))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin2_rpow (by positivity))
      (Real.sqrt_nonneg _)) hlhs_le
  have hrpow_pos : 0 < r ^ (d - 1) := pow_pos hr _
  rw [div_pow] at hineq1
  calc
    Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (s / 2) * Real.pi ^ (-s) * r ^ (d - 1) * ξ r ^ s =
        (Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (s / 2) * Real.pi ^ (-s) * ξ r ^ s) *
          r ^ (d - 1) := by ring
    _ ≤ (ξ r ^ (d - 1) / r ^ (d - 1) * (-deriv ξ r)) * r ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hineq1 hrpow_pos.le
    _ = ξ r ^ (d - 1) * (-deriv ξ r) := by field_simp [hrpow_pos.ne']

/-- Rigorous algebraic tail bound for any unit-charge Skyrmion solution `ξ` on `[R, ∞)` taking
values in `(0, π / 2]` when `d < s`. Unlike `arXiv:2108.08694v3` lines 369–371 (see `README.md`
`## Formalization Notes`), which assert the asymptotic power-law profile itself bounds `ξ` for
arbitrary `R` and deduce `1 ≤ s ≤ d` finiteness by an unproved monotonicity heuristic, this
supplies an explicit solution-dependent constant `C > 0` on `[R, ∞)` where `ξ ≤ π / 2`. -/
theorem firstSubmodel_tail_bound_of_gt {d : ℕ} {s γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : (d : ℝ) < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ici R))
    (hξ_range : ∀ r ∈ Set.Ici R, ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : ∀ r ∈ Set.Ici R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r) :
    ∃ C > 0, ∀ r ≥ R, ξ r ≤ C * r ^ (-(d : ℝ) / (s - (d : ℝ))) := by
  let q : ℝ := s - (d : ℝ)
  have hq_pos : 0 < q := sub_pos.mpr hsd
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.cast_pos.mpr hd) hsd.le
  let c₀ : ℝ := Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ (s / 2) * Real.pi ^ (-s)
  let B₁ : ℝ := q * c₀ / (d : ℝ)
  have hB₁_pos : 0 < B₁ := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  let g : ℝ → ℝ := fun r ↦ ξ r ^ (-q) - B₁ * r ^ d
  have hg_cont : ContinuousOn g (Set.Ici R) :=
    (hξ_diff.continuousOn.rpow_const fun r hr ↦ Or.inl (hξ_range r hr).1.ne').sub
      (continuousOn_const.mul (continuous_pow d).continuousOn)
  have hg_deriv : ∀ r ∈ Set.Ioi R, HasDerivAt g
      ((-q) * ξ r ^ (-q - 1) * deriv ξ r - B₁ * ((d : ℝ) * r ^ (d - 1))) r := fun r hr ↦ by
    have hdiff_r := hξ_diff.differentiableAt
      (mem_nhds_iff.mpr ⟨Set.Ioi R, Ioi_subset_Ici_self, isOpen_Ioi, hr⟩)
    exact ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl (hξ_range r hr.le).1.ne')).comp r
      hdiff_r.hasDerivAt).sub ((hasDerivAt_pow d r).const_mul B₁)
  have hg_nonneg : ∀ r ∈ interior (Set.Ici R), 0 ≤ deriv g r := by
    intro r hr; rw [interior_Ici] at hr
    have hξr_pos : 0 < ξ r := (hξ_range r hr.le).1
    have hineq2 := bogomolnyiPm_skyrmion_ode_ineq hs_pos hγ₀ hγd (hR.trans hr)
      (hξ_range r hr.le) (hbog r hr.le)
    have hξ_split : ξ r ^ (-q - 1) * ξ r ^ s = ξ r ^ (d - 1) := by
      rw [← Real.rpow_add hξr_pos, ← Real.rpow_natCast (ξ r) (d - 1)]
      congr 1; dsimp only [q]; rw [Nat.cast_sub hd, Nat.cast_one]; ring
    have hineq3 : c₀ * r ^ (d - 1) ≤ ξ r ^ (-q - 1) * (-deriv ξ r) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hξr_pos s)
      calc
        (c₀ * r ^ (d - 1)) * ξ r ^ s = c₀ * r ^ (d - 1) * ξ r ^ s := rfl
        _ ≤ ξ r ^ (d - 1) * (-deriv ξ r) := hineq2
        _ = (ξ r ^ (-q - 1) * (-deriv ξ r)) * ξ r ^ s := by rw [← hξ_split]; ring
    have hB₁_eq : B₁ * ((d : ℝ) * r ^ (d - 1)) = q * (c₀ * r ^ (d - 1)) := by
      dsimp only [B₁]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)]
    rw [(hg_deriv r hr).deriv, hB₁_eq]; nlinarith [hineq3]
  have hg_mono : MonotoneOn g (Set.Ici R) := monotoneOn_of_deriv_nonneg (convex_Ici R) hg_cont
    (fun r hr ↦ by
      rw [interior_Ici] at hr; exact (hg_deriv r hr).differentiableAt.differentiableWithinAt)
    hg_nonneg
  let M₀ : ℝ := ξ R ^ (-q)
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos (hξ_range R (le_rfl : R ∈ Set.Ici R)).1 _
  let c₁ : ℝ := min (B₁ / 2) (M₀ / (2 * R ^ d))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁ ^ (-1 / q), Real.rpow_pos_of_pos hc₁_pos _, fun r hr ↦ ?_⟩
  have hgr : g R ≤ g r := hg_mono (le_rfl : R ∈ Set.Ici R) hr hr
  have hlb : M₀ + B₁ * (r ^ d - R ^ d) ≤ ξ r ^ (-q) := by dsimp only [g, M₀] at hgr ⊢; linarith
  have hc₁_r : c₁ * r ^ d ≤ ξ r ^ (-q) := by
    by_cases hcmp : r ^ d ≤ 2 * R ^ d
    · have hsub_nn : 0 ≤ B₁ * (r ^ d - R ^ d) :=
        mul_nonneg hB₁_pos.le (sub_nonneg.mpr (pow_le_pow_left₀ hR.le hr d))
      calc
        c₁ * r ^ d ≤ (M₀ / (2 * R ^ d)) * (2 * R ^ d) :=
          mul_le_mul (min_le_right _ _) hcmp (pow_nonneg (hR.le.trans hr) d) (by positivity)
        _ = M₀ := div_mul_cancel₀ _ (by positivity)
        _ ≤ ξ r ^ (-q) := by linarith
    · push Not at hcmp
      have h1 : c₁ * r ^ d ≤ (B₁ / 2) * r ^ d :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (hR.le.trans hr) d)
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) * r ^ d ≤ r ^ d - R ^ d)
        hB₁_pos.le]
  have hξ_pos : 0 < ξ r := (hξ_range r hr).1
  have hr_pos : 0 < r := hR.trans_le hr
  have hpow_flip : (ξ r ^ (-q)) ^ (-1 / q) ≤ (c₁ * r ^ d) ^ (-1 / q) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc₁_pos (pow_pos hr_pos d)) hc₁_r
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq_pos.le)
  have hlhs_simp : (ξ r ^ (-q)) ^ (-1 / q) = ξ r := by
    rw [← Real.rpow_mul hξ_pos.le, show (-q) * (-1 / q) = 1 by field_simp [hq_pos.ne'],
      Real.rpow_one]
  have hrhs_simp : (c₁ * r ^ d) ^ (-1 / q) = c₁ ^ (-1 / q) * r ^ (-(d : ℝ) / (s - (d : ℝ))) := by
    rw [Real.mul_rpow hc₁_pos.le (pow_nonneg hr_pos.le d), ← Real.rpow_natCast r d,
      ← Real.rpow_mul hr_pos.le]
    congr 2; dsimp only [q]; ring
  rwa [hlhs_simp, hrhs_simp] at hpow_flip

private lemma firstSubmodel_pot_continuousOn {d : ℕ} {γ₀ s : ℝ} {ξ : ℝ → ℝ} {S : Set ℝ}
    (hs : 0 ≤ s) (hξ_cont : ContinuousOn ξ S) :
    ContinuousOn (fun r : ℝ ↦ r ^ (d - 1) * (2 * (γ₀ * pionMassPotential s (ξ r)))) S := by
  have hgeq : (fun r : ℝ ↦ r ^ (d - 1) * (2 * (γ₀ * pionMassPotential s (ξ r)))) =
      fun r ↦ r ^ (d - 1) * (2 * (γ₀ * (1 - Real.cos (ξ r)) ^ s)) := by
    ext r; simp only [pionMassPotential_apply]
  rw [hgeq]
  exact (continuous_pow (d - 1)).continuousOn.mul (continuousOn_const.mul
    (continuousOn_const.mul ((continuousOn_const.sub (Real.continuous_cos.continuousOn.comp
      hξ_cont (mapsTo_univ _ _))).rpow_const fun _ _ ↦ Or.inr hs)))

private lemma firstSubmodel_pot_le {γ₀ s θ : ℝ} (hγ₀ : 0 ≤ γ₀) (hs : 0 ≤ s)
    (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) :
    2 * (γ₀ * pionMassPotential s θ) ≤ (2 * γ₀ / (2 : ℝ) ^ s) * θ ^ (2 * s) := by
  have hsin2_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hpot := (pionMassPotential_eq_two_pow_mul_sin_rpow s θ hsin2_nn).1
  have hξ_rpow : Real.sin (θ / 2) ^ (2 * s) ≤ (θ / 2) ^ (2 * s) :=
    Real.rpow_le_rpow hsin2_nn (Real.sin_le (by linarith [hθ.1])) (by positivity)
  have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
  calc
    2 * (γ₀ * pionMassPotential s θ) = 2 * γ₀ * ((2 : ℝ) ^ s * Real.sin (θ / 2) ^ (2 * s)) := by
      rw [hpot]; ring
    _ ≤ 2 * γ₀ * ((2 : ℝ) ^ s * (θ / 2) ^ (2 * s)) := by gcongr
    _ = (2 * γ₀ / (2 : ℝ) ^ s) * θ ^ (2 * s) := by
      rw [div_eq_mul_inv, Real.mul_rpow hθ.1.le (by norm_num),
        show (2 : ℝ)⁻¹ ^ (2 * s) = ((2 : ℝ) ^ (2 * s))⁻¹ by rw [Real.inv_rpow (by norm_num)],
        show (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ s by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring]
      field_simp [h2s_ne]

/-- Energy density tail integrability on `[R, ∞)` for any genuine Skyrmion solution in `s > d`,
rigorously proving the tail bound asserted without proof for arbitrary `R` in `arXiv:2108.08694v3`
lines 369–371 (see `README.md` `## Formalization Notes`). -/
theorem integrableOn_firstSubmodelEnergyDensity_tail_of_gt {d : ℕ} {s γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : (d : ℝ) < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ici R))
    (hξ_range : ∀ r ∈ Set.Ici R, ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : ∀ r ∈ Set.Ici R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
      (Set.Ici R) volume := by
  obtain ⟨C, hC_pos, hC⟩ := firstSubmodel_tail_bound_of_gt hd hsd hγ₀ hγd hR
    hξ_diff hξ_range hbog
  have hsd_pos : 0 < s - (d : ℝ) := sub_pos.mpr hsd
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.cast_pos.mpr hd) hsd.le
  have hexp : (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) < -1 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpos : 0 < (d : ℝ) * (s + (d : ℝ)) / (s - (d : ℝ)) := by positivity
    have hid : (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) =
        -1 - (d : ℝ) * (s + (d : ℝ)) / (s - (d : ℝ)) := by
      field_simp [hsd_pos.ne']; ring
    linarith
  let K : ℝ := (2 * γ₀ / (2 : ℝ) ^ s) * C ^ (2 * s)
  have hdom_int : IntegrableOn
      (fun r : ℝ ↦ K * r ^ ((d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ))))
      (Set.Ici R) volume :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hexp hR)).const_mul K
  let g : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (2 * (γ₀ * pionMassPotential s (ξ r)))
  have hg_cont := firstSubmodel_pot_continuousOn (d := d) (γ₀ := γ₀) hs_pos.le hξ_diff.continuousOn
  have hg_int : IntegrableOn g (Set.Ici R) volume := by
    refine hdom_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦ ?_)
    have hr_pos : 0 < r := hR.trans_le hr
    have hξr := hξ_range r hr
    have hξ_ub : ξ r ^ (2 * s) ≤ (C * r ^ (-(d : ℝ) / (s - (d : ℝ)))) ^ (2 * s) :=
      Real.rpow_le_rpow hξr.1.le (hC r hr) (by positivity)
    have hg_nn : 0 ≤ g r := mul_nonneg (pow_nonneg hr_pos.le _)
      (mul_nonneg zero_le_two (mul_nonneg hγ₀.le (pionMassPotential_nonneg s (ξ r))))
    rw [Real.norm_of_nonneg hg_nn]
    calc
      g r ≤ r ^ (d - 1) * ((2 * γ₀ / (2 : ℝ) ^ s) * ξ r ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left (firstSubmodel_pot_le hγ₀.le hs_pos.le hξr)
          (pow_nonneg hr_pos.le _)
      _ ≤ r ^ (d - 1) * ((2 * γ₀ / (2 : ℝ) ^ s) *
            (C * r ^ (-(d : ℝ) / (s - (d : ℝ)))) ^ (2 * s)) := by gcongr
      _ = K * r ^ ((d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ))) := by
        rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le,
          ← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one,
          show (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) =
            ((d : ℝ) - 1) + (-(d : ℝ) / (s - (d : ℝ))) * (2 * s) by ring,
          Real.rpow_add hr_pos]
        dsimp only [K]; ring
  refine hg_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ici
  dsimp only [g]
  rw [(firstSubmodelPm_energyDensity_equipartition (σ := -1) (by norm_num) hγ₀.le hγd
    (hbog r hr)).2]

/-- Super-exponential tail decay `ξ r ≤ ξ R * exp (-c * (r ^ d - R ^ d))` in the `s = d`
critical regime. -/
theorem firstSubmodel_tail_bound_of_eq {d : ℕ} {γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ici R))
    (hξ_range : ∀ r ∈ Set.Ici R, ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : ∀ r ∈ Set.Ici R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd (d : ℝ) ξ r) :
    ∃ c > 0, ∀ r ≥ R, ξ r ≤ ξ R * Real.exp (-c * (r ^ d - R ^ d)) := by
  let c₀ : ℝ := Real.sqrt (γ₀ / γd) * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let c : ℝ := c₀ / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_pos : 0 < c := div_pos hc₀_pos hd_pos
  let g : ℝ → ℝ := fun r ↦ Real.log (ξ r) + c * r ^ d
  have hg_cont : ContinuousOn g (Set.Ici R) :=
    (ContinuousOn.log hξ_diff.continuousOn fun r hr ↦ (hξ_range r hr).1.ne').add
      (continuousOn_const.mul (continuous_pow d).continuousOn)
  have hg_deriv : ∀ r ∈ Set.Ioi R,
      HasDerivAt g (deriv ξ r / ξ r + c * ((d : ℝ) * r ^ (d - 1))) r := fun r hr ↦ by
    have hdiff_r := hξ_diff.differentiableAt
      (mem_nhds_iff.mpr ⟨Set.Ioi R, Ioi_subset_Ici_self, isOpen_Ioi, hr⟩)
    have hlog := (Real.hasDerivAt_log (hξ_range r hr.le).1.ne').comp r hdiff_r.hasDerivAt
    exact (hlog.add ((hasDerivAt_pow d r).const_mul c)).congr_deriv (by ring)
  have hg_nonpos : ∀ r ∈ interior (Set.Ici R), deriv g r ≤ 0 := by
    intro r hr; rw [interior_Ici] at hr
    have hξr_pos : 0 < ξ r := (hξ_range r hr.le).1
    have hineq2 := bogomolnyiPm_skyrmion_ode_ineq hd_pos hγ₀ hγd (hR.trans hr)
      (hξ_range r hr.le) (hbog r hr.le)
    have hξ_split : ξ r ^ (d : ℝ) = ξ r ^ (d - 1) * ξ r := by
      rw [Real.rpow_natCast, ← pow_succ (ξ r) (d - 1), Nat.sub_add_cancel hd]
    have hineq3 : c₀ * r ^ (d - 1) * ξ r ≤ -deriv ξ r := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hξr_pos (d - 1))
      calc
        (c₀ * r ^ (d - 1) * ξ r) * ξ r ^ (d - 1) =
            c₀ * r ^ (d - 1) * (ξ r ^ (d - 1) * ξ r) := by ring
        _ ≤ ξ r ^ (d - 1) * (-deriv ξ r) := by dsimp only [c₀]; rwa [← hξ_split]
        _ = (-deriv ξ r) * ξ r ^ (d - 1) := by ring
    have hc_eq : c * ((d : ℝ) * r ^ (d - 1)) = c₀ * r ^ (d - 1) := by
      dsimp only [c]; field_simp [hd_pos.ne']
    rw [(hg_deriv r hr).deriv, hc_eq, div_add' _ _ _ hξr_pos.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hξr_pos.le
  have hg_anti : AntitoneOn g (Set.Ici R) := antitoneOn_of_deriv_nonpos (convex_Ici R) hg_cont
    (fun r hr ↦ by
      rw [interior_Ici] at hr; exact (hg_deriv r hr).differentiableAt.differentiableWithinAt)
    hg_nonpos
  refine ⟨c, hc_pos, fun r hr ↦ ?_⟩
  have hgr : g r ≤ g R := hg_anti (le_rfl : R ∈ Set.Ici R) hr hr
  have hexp_le := Real.exp_le_exp.mpr (by dsimp only [g] at hgr; linarith :
    Real.log (ξ r) ≤ Real.log (ξ R) + (-c * (r ^ d - R ^ d)))
  rwa [Real.exp_log (hξ_range r hr).1, Real.exp_add,
    Real.exp_log (hξ_range R (le_rfl : R ∈ Set.Ici R)).1] at hexp_le

/-- Helper: `IntegrableOn (fun r ↦ r ^ (d - 1) * Real.exp (-a * r)) (Set.Ioi 0) volume` for
`1 ≤ d` and `0 < a`. -/
private lemma integrableOn_Ioi_pow_mul_exp_neg_mul {d : ℕ} {a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * Real.exp (-a * r)) (Set.Ioi 0) volume := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((d : ℝ) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (Nat.cast_pos.mpr hd)
  have hind : Integrable
      ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ ((d : ℝ) - 1))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hgam
  have hscaled : IntegrableOn (fun r : ℝ ↦ Real.exp (-(a * r)) * (a * r) ^ ((d : ℝ) - 1))
      (Set.Ioi 0) volume := by
    refine (hind.comp_mul_left' ha.ne').integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have har : a * r ∈ Set.Ioi (0 : ℝ) := mul_pos ha hr
    simp [Set.indicator_of_mem har]
  refine IntegrableOn.congr_fun (hscaled.const_mul (a ^ (-((d : ℝ) - 1)))) (fun r hr ↦ ?_)
    measurableSet_Ioi
  have hr_pos : 0 < r := hr
  rw [Real.mul_rpow ha.le hr_pos.le, ← Real.rpow_natCast r (d - 1), Nat.cast_sub hd,
    Nat.cast_one]
  have hpow_a : a ^ (-((d : ℝ) - 1)) * a ^ ((d : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  calc
    a ^ (-((d : ℝ) - 1)) * (Real.exp (-(a * r)) * (a ^ ((d : ℝ) - 1) * r ^ ((d : ℝ) - 1))) =
        (a ^ (-((d : ℝ) - 1)) * a ^ ((d : ℝ) - 1)) *
          (r ^ ((d : ℝ) - 1) * Real.exp (-a * r)) := by
      rw [neg_mul]; ring
    _ = r ^ ((d : ℝ) - 1) * Real.exp (-a * r) := by rw [hpow_a, one_mul]

/-- Tail energy integrability on `[R, ∞)` in the critical `s = d` super-exponential regime. -/
theorem integrableOn_firstSubmodelEnergyDensity_tail_of_eq {d : ℕ} {γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ici R))
    (hξ_range : ∀ r ∈ Set.Ici R, ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : ∀ r ∈ Set.Ici R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd (d : ℝ) ξ r) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd (d : ℝ) ξ r)
      (Set.Ici R) volume := by
  obtain ⟨c, hc_pos, hc⟩ := firstSubmodel_tail_bound_of_eq hd hγ₀ hγd hR hξ_diff hξ_range hbog
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let a : ℝ := (2 * (d : ℝ) * c) * R ^ (d - 1)
  have ha_pos : 0 < a := by positivity
  let K : ℝ := (2 * γ₀ / (2 : ℝ) ^ (d : ℝ)) * ξ R ^ (2 * d) * Real.exp (a * R)
  have hdom : IntegrableOn (fun r : ℝ ↦ K * (r ^ (d - 1) * Real.exp (-a * r))) (Set.Ici R)
      volume :=
    ((integrableOn_Ioi_pow_mul_exp_neg_mul hd ha_pos).mono_set
      (fun _ hr ↦ hR.trans_le hr)).const_mul K
  let g : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (2 * (γ₀ * pionMassPotential (d : ℝ) (ξ r)))
  have hg_cont := firstSubmodel_pot_continuousOn (d := d) (γ₀ := γ₀) hd_pos.le hξ_diff.continuousOn
  have hg_int : IntegrableOn g (Set.Ici R) volume := by
    refine hdom.mono' (hg_cont.aestronglyMeasurable measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦ ?_)
    have hr_pos : 0 < r := hR.trans_le hr
    have hξr := hξ_range r hr
    have hpow_diff : R ^ (d - 1) * (r - R) ≤ r ^ d - R ^ d := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
      rw [Nat.add_sub_cancel, pow_succ' r m, pow_succ' R m]
      have hrm_nn : 0 ≤ r ^ m - R ^ m := sub_nonneg.mpr (pow_le_pow_left₀ hR.le hr m)
      nlinarith
    have hξ_rpow_ub : ξ r ^ (2 * (d : ℝ)) ≤
        (ξ R * Real.exp (-c * (r ^ d - R ^ d))) ^ (2 * (d : ℝ)) :=
      Real.rpow_le_rpow hξr.1.le (hc r hr) (by positivity)
    have hexp_mul : (Real.exp (-c * (r ^ d - R ^ d))) ^ (2 * (d : ℝ)) =
        Real.exp (-((2 * (d : ℝ) * c) * (r ^ d - R ^ d))) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hexp_le : Real.exp (-((2 * (d : ℝ) * c) * (r ^ d - R ^ d))) ≤
        Real.exp (a * R) * Real.exp (-a * r) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul_diff : a * (r - R) ≤ (2 * (d : ℝ) * c) * (r ^ d - R ^ d) := by
        dsimp only [a]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_diff (by positivity)
      linarith
    have hg_nn : 0 ≤ g r := mul_nonneg (pow_nonneg hr_pos.le _)
      (mul_nonneg zero_le_two (mul_nonneg hγ₀.le (pionMassPotential_nonneg (d : ℝ) (ξ r))))
    have hξR_nn : 0 ≤ ξ R := (hξ_range R (le_rfl : R ∈ Set.Ici R)).1.le
    have hrpow_prod : (ξ R * Real.exp (-c * (r ^ d - R ^ d))) ^ (2 * (d : ℝ)) =
        ξ R ^ (2 * d) * Real.exp (-((2 * (d : ℝ) * c) * (r ^ d - R ^ d))) := by
      rw [Real.mul_rpow hξR_nn (Real.exp_pos _).le, hexp_mul,
        ← Real.rpow_natCast (ξ R) (2 * d), Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.norm_of_nonneg hg_nn]
    calc
      g r ≤ r ^ (d - 1) * ((2 * γ₀ / (2 : ℝ) ^ (d : ℝ)) * ξ r ^ (2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (firstSubmodel_pot_le hγ₀.le hd_pos.le hξr)
          (pow_nonneg hr_pos.le _)
      _ ≤ r ^ (d - 1) * ((2 * γ₀ / (2 : ℝ) ^ (d : ℝ)) *
            (ξ R * Real.exp (-c * (r ^ d - R ^ d))) ^ (2 * (d : ℝ))) := by gcongr
      _ = r ^ (d - 1) * ((2 * γ₀ / (2 : ℝ) ^ (d : ℝ)) * (ξ R ^ (2 * d) *
            Real.exp (-((2 * (d : ℝ) * c) * (r ^ d - R ^ d))))) := by rw [hrpow_prod]
      _ ≤ r ^ (d - 1) * ((2 * γ₀ / (2 : ℝ) ^ (d : ℝ)) *
            (ξ R ^ (2 * d) * (Real.exp (a * R) * Real.exp (-a * r)))) := by gcongr
      _ = K * (r ^ (d - 1) * Real.exp (-a * r)) := by dsimp only [K]; ring
  refine hg_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ici
  dsimp only [g]
  rw [(firstSubmodelPm_energyDensity_equipartition (σ := -1) (by norm_num) hγ₀.le hγd
    (hbog r hr)).2]

/-- Local integrability on `(0, R]` of `r ^ (d - 1) * firstSubmodelEnergyDensity` for any
continuous profile solving the signed Bogomolnyi equation on `(0, R)`. -/
private lemma integrableOn_Ioc_firstSubmodelEnergyDensity {σ : ℝ} {d : ℕ} {γ₀ γd s R : ℝ}
    {ξ : ℝ → ℝ} (hσ : σ ^ 2 = 1) (hs : 0 < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 ≤ R)
    (hξ_cont : ContinuousOn ξ (Set.Icc 0 R))
    (hbog : ∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd s ξ r) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
      (Set.Ioc 0 R) volume := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  · let g : ℝ → ℝ := fun r ↦ r ^ (d - 1) * (2 * (γ₀ * pionMassPotential s (ξ r)))
    have hg_Ioo : IntegrableOn g (Set.Ioo 0 R) volume :=
      (firstSubmodel_pot_continuousOn (d := d) (γ₀ := γ₀) hs.le hξ_cont).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hf_Ioo : IntegrableOn
        (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
        (Set.Ioo 0 R) volume :=
      hg_Ioo.congr_fun (fun r hr ↦ by
        dsimp only [g]
        rw [(firstSubmodelPm_energyDensity_equipartition hσ hγ₀.le hγd (hbog r hr)).2])
        measurableSet_Ioo
    exact hf_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Compacton-regime finite energy on `[0, R]` for `0 < s < d` (`IntervalIntegrable`). -/
theorem intervalIntegrable_firstSubmodelEnergyDensity_of_lt {d : ℕ} {γ₀ γd s R : ℝ}
    {ξ : ℝ → ℝ} (hs : 0 < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 ≤ R)
    (hξ_cont : ContinuousOn ξ (Set.Icc 0 R))
    (hbog : ∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
      volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
    (integrableOn_Ioc_firstSubmodelEnergyDensity (by norm_num) hs hγ₀ hγd hR hξ_cont hbog)

/-- Compacton-regime finite total energy on `(0, ∞)` when `ξ` vanishes identically for `r ≥ R`.
-/
theorem integrableOn_firstSubmodelEnergyDensity_Ioi_of_compacton {d : ℕ} {γ₀ γd s R : ℝ}
    {ξ : ℝ → ℝ} (hs : 0 < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_cont : ContinuousOn ξ (Set.Icc 0 R))
    (hbog : ∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r)
    (hvanish : ∀ r ≥ R, ξ r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
      (Set.Ioi 0) volume := by
  have hIoc := integrableOn_Ioc_firstSubmodelEnergyDensity (by norm_num) hs hγ₀ hγd hR.le
    hξ_cont hbog
  have hIoi_R : IntegrableOn
      (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
      (Set.Ioi R) volume := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioi
    have heq : ξ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun t ht ↦ hvanish t ht.le
    have hderiv : deriv ξ r = 0 := by rw [heq.deriv_eq, deriv_const]
    have hξr : ξ r = 0 := hvanish r hr.le
    rw [firstSubmodelEnergyDensity_apply, firstSubmodelKineticDensity_apply,
      firstSubmodelPotentialDensity_apply, hξr, hderiv, zero_pow two_ne_zero, mul_zero,
      zero_add, pionMassPotential_apply, Real.cos_zero, sub_self, Real.zero_rpow hs.ne',
      mul_zero, mul_zero]
  exact (hIoc.union hIoi_R).mono_set fun r hr ↦
    (le_or_gt r R).elim (fun h ↦ Or.inl ⟨hr, h⟩) Or.inr

/-- Finite total energy on `(0, ∞)` for any global unit-charge Skyrmion solution in `s > d`. -/
theorem integrableOn_firstSubmodelEnergyDensity_Ioi_of_gt {d : ℕ} {s γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : (d : ℝ) < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ici R))
    (hξ_range : ∀ r ∈ Set.Ici R, ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : ∀ r ∈ Set.Ioi 0, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd s ξ r) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd s ξ r)
      (Set.Ioi 0) volume := by
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.cast_pos.mpr hd) hsd.le
  have hIoc := integrableOn_Ioc_firstSubmodelEnergyDensity (by norm_num) hs_pos hγ₀ hγd hR.le
    (hξ_cont.mono (Set.Icc_subset_Ici_self)) (fun r hr ↦ hbog r hr.1)
  have hIci := integrableOn_firstSubmodelEnergyDensity_tail_of_gt hd hsd hγ₀ hγd hR
    hξ_diff hξ_range (fun r hr ↦ hbog r (hR.trans_le hr))
  exact (hIoc.union hIci).mono_set fun r hr ↦
    (le_or_gt r R).elim (fun h ↦ Or.inl ⟨hr, h⟩) (fun h ↦ Or.inr h.le)

/-- Finite total energy on `(0, ∞)` for any global unit-charge Skyrmion solution in `s = d`. -/
theorem integrableOn_firstSubmodelEnergyDensity_Ioi_of_eq {d : ℕ} {γ₀ γd R : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hR : 0 < R)
    (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ_diff : DifferentiableOn ℝ ξ (Set.Ici R))
    (hξ_range : ∀ r ∈ Set.Ici R, ξ r ∈ Set.Ioc 0 (Real.pi / 2))
    (hbog : ∀ r ∈ Set.Ioi 0, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γd (d : ℝ) ξ r) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * firstSubmodelEnergyDensity d 1 γ₀ γd (d : ℝ) ξ r)
      (Set.Ioi 0) volume := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hIoc := integrableOn_Ioc_firstSubmodelEnergyDensity (by norm_num) hd_pos hγ₀ hγd hR.le
    (hξ_cont.mono (Set.Icc_subset_Ici_self)) (fun r hr ↦ hbog r hr.1)
  have hIci := integrableOn_firstSubmodelEnergyDensity_tail_of_eq hd hγ₀ hγd hR
    hξ_diff hξ_range (fun r hr ↦ hbog r (hR.trans_le hr))
  exact (hIoc.union hIci).mono_set fun r hr ↦
    (le_or_gt r R).elim (fun h ↦ Or.inl ⟨hr, h⟩) (fun h ↦ Or.inr h.le)

/-! ### 6. Dimension Monotonicity of Critical (`s = d`) Profiles (Line 343, Figure 3) -/

private lemma scaledKernel_den_pos {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 0 < 1 - x * t ^ 2 := by
  have : t ^ 2 ≤ 1 := by nlinarith
  nlinarith

private lemma scaledKernel_cont (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) / (1 - x * t ^ 2)) (Set.Icc 0 1) :=
  (continuousOn_const.mul (continuous_pow (k - 1)).continuousOn).div
    (continuousOn_const.sub (continuousOn_const.mul (continuous_pow 2).continuousOn))
    fun _ ht ↦ (scaledKernel_den_pos hx0 hx1 ht.1 ht.2).ne'

private lemma scaledKernel_int_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < ∫ t in (0 : ℝ)..1, (k : ℝ) * t ^ (k - 1) / (1 - x * t ^ 2) :=
  intervalIntegral.integral_pos zero_lt_one (scaledKernel_cont k hx0 hx1)
    (fun t ht ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.1.le _))
      (scaledKernel_den_pos hx0 hx1 ht.1.le ht.2).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, div_pos (mul_pos (Nat.cast_pos.mpr hk) (by positivity))
      (scaledKernel_den_pos hx0 hx1 (by norm_num) (by norm_num))⟩

private lemma integral_nat_mul_pow_pred {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, (k : ℝ) * t ^ (k - 1) = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (by omega : k - 1 + 1 ≠ 0), sub_zero, Nat.cast_sub hk, Nat.cast_one,
    sub_add_cancel, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_firstSubmodelImplicitEq_nhds_pi {d : ℕ} :
    Tendsto (firstSubmodelImplicitEq d) (𝓝 Real.pi) (𝓝 0) := by
  have hcos : Tendsto (fun θ : ℝ ↦ Real.cos (θ / 2)) (𝓝 Real.pi) (𝓝 0) := by
    have h : ContinuousAt (fun θ : ℝ ↦ Real.cos (θ / 2)) Real.pi :=
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
    simpa only [Real.cos_pi_div_two] using h.tendsto
  have hhg := (hasDerivAt_ordinaryHypergeometric (1 : ℝ) ((d : ℝ) / 2)
    (c := (2 + (d : ℝ)) / 2) (fun _ ↦ by positivity) (z := (0 : ℝ))
    (by norm_num)).continuousAt.tendsto.comp (by simpa only [zero_pow two_ne_zero] using hcos.pow 2)
  have hpow : Tendsto (fun θ : ℝ ↦ Real.cos (θ / 2) ^ d / (d : ℝ)) (𝓝 Real.pi) (𝓝 0) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · simpa only [zero_pow hd0, zero_div] using (hcos.pow d).div_const (d : ℝ)
  refine Tendsto.congr (fun θ ↦ (firstSubmodelImplicitEq_apply d θ).symm) ?_
  simpa only [Function.comp_def, zero_mul] using hpow.mul hhg

/-- Scaled integral representation of `firstSubmodelImplicitEq d θ` for `1 ≤ d` and `0 < θ ≤ π`.
-/
theorem firstSubmodelImplicitEq_eq_scaled_integral {d : ℕ} (hd : 1 ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    (d : ℝ) * firstSubmodelImplicitEq d θ =
      Real.cos (θ / 2) ^ d *
        ∫ t in (0 : ℝ)..1, (d : ℝ) * t ^ (d - 1) / (1 - Real.cos (θ / 2) ^ 2 * t ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ (d : ℝ) * s ^ (d - 1) / (1 - s ^ 2)
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..(Real.cos (t / 2)), g s
  have hg_cont : ContinuousOn g (Set.Ioo (-1) 1) :=
    (continuousOn_const.mul (continuous_pow (d - 1)).continuousOn).div
      (continuousOn_const.sub (continuous_pow 2).continuousOn)
      fun _ hs ↦ by nlinarith [hs.1, hs.2]
  have hderiv : ∀ t ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun u : ℝ ↦ (d : ℝ) * firstSubmodelImplicitEq d u - F u) 0 t := by
    intro t ht
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have hc_lt1 : Real.cos (t / 2) < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (t / 2), sq_pos_of_pos hsin_pos]
    have hc_mem : Real.cos (t / 2) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hc_lt1⟩
    have hg_int : IntervalIntegrable g volume 0 (Real.cos (t / 2)) :=
      (hg_cont.mono fun s hs ↦ by
        rw [Set.uIcc_of_le hcos_pos.le] at hs
        exact ⟨by linarith [hs.1], hs.2.trans_lt hc_lt1⟩).intervalIntegrable
    have hcos_d : HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
      simpa only [Function.comp_def, id_eq, mul_one, one_div, neg_mul] using
        (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    have hF := (intervalIntegral.integral_hasDerivAt_right hg_int
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo _ hc_mem)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hc_mem))).comp t hcos_d
    refine (((hasDerivAt_firstSubmodelImplicitEq hd ht).const_mul (d : ℝ)).sub hF).congr_deriv
      (sub_eq_zero.mpr ?_)
    have h1c : 1 - Real.cos (t / 2) ^ 2 = Real.sin (t / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin2t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
    have h2d : (2 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (d - 1) * 2 := by
      rw [Real.rpow_natCast, ← pow_succ, Nat.sub_add_cancel hd]
    have hsd : Real.sin (t / 2) ^ d = Real.sin (t / 2) ^ (d - 1) * Real.sin (t / 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    dsimp only [Function.comp_apply, g]; rw [h1c, hsin2t, mul_pow, mul_pow, h2d, hsd]
    field_simp [hsin_pos.ne', (pow_ne_zero (d - 1) (by norm_num : (2 : ℝ) ≠ 0))]
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv)
  have hC0 : (0 : ℝ) = C := by
    have hL_lim : Tendsto (fun t : ℝ ↦ (d : ℝ) * firstSubmodelImplicitEq d t)
        (𝓝[<] Real.pi) (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_firstSubmodelImplicitEq_nhds_pi.const_mul (d : ℝ)).mono_left nhdsWithin_le_nhds
    have hprim : ContinuousAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) 0 :=
      (intervalIntegral.integral_hasDerivAt_right (by simp)
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo _ (by norm_num))
        (hg_cont.continuousAt (isOpen_Ioo.mem_nhds (by norm_num)))).continuousAt
    have hcos_lim : Tendsto (fun t : ℝ ↦ Real.cos (t / 2)) (𝓝[<] Real.pi) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ Real.cos (t / 2)) Real.pi :=
        (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
      rw [show (0 : ℝ) = Real.cos (Real.pi / 2) from Real.cos_pi_div_two.symm]
      exact h.tendsto.mono_left nhdsWithin_le_nhds
    have hF_lim : Tendsto F (𝓝[<] Real.pi) (𝓝 0) := by
      simpa only [Function.comp_def, intervalIntegral.integral_same] using
        hprim.tendsto.comp hcos_lim
    exact tendsto_nhds_unique (by simpa only [sub_zero] using hL_lim.sub hF_lim)
      (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT Real.pi_pos)
        fun t ht ↦ (hC t ht).symm))
  rcases eq_or_lt_of_le hθpi with rfl | hθlt
  · simp [firstSubmodelImplicitEq_apply, Real.cos_pi_div_two, zero_pow (by omega : d ≠ 0)]
  · have hc_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := g) hc_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hint_eq : ∫ t in (0 : ℝ)..1, g (Real.cos (θ / 2) * t) = Real.cos (θ / 2) ^ (d - 1) *
        ∫ t in (0 : ℝ)..1, (d : ℝ) * t ^ (d - 1) / (1 - Real.cos (θ / 2) ^ 2 * t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; rw [mul_pow, mul_pow]; ring
    have hF_eq : F θ = Real.cos (θ / 2) ^ d *
        ∫ t in (0 : ℝ)..1, (d : ℝ) * t ^ (d - 1) / (1 - Real.cos (θ / 2) ^ 2 * t ^ 2) := by
      have h1 : F θ = Real.cos (θ / 2) * ((Real.cos (θ / 2))⁻¹ * F θ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      dsimp only [F] at h1 ⊢
      rw [h1, ← hsub, hint_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
    linarith [hC θ ⟨hθ0, hθlt⟩]

private lemma weighted_amgm_pow_lt {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    (1 + ((d + 1 : ℝ) / (d : ℝ)) * x) ^ d < (1 + x) ^ (d + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let t : ℝ := (1 + x) ^ (1 / (d : ℝ))
  have ht1 : 1 < t := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one (by linarith) (by positivity)
  have htd : t ^ d = 1 + x := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hsum_lt : ∑ k ∈ Finset.range d, t ^ k < (d : ℝ) * t ^ d := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hd⟩
        fun _ hk ↦ pow_lt_pow_right₀ ht1 (Finset.mem_range.mp hk)
  have hmul_lt : t ^ d - 1 < (d : ℝ) * t ^ (d + 1) - (d : ℝ) * t ^ d := by
    have h := mul_lt_mul_of_pos_right hsum_lt (sub_pos.mpr ht1)
    rw [geom_sum_mul] at h
    linarith [show (d : ℝ) * t ^ d * (t - 1) = (d : ℝ) * t ^ (d + 1) - (d : ℝ) * t ^ d by
      rw [pow_succ']; ring]
  have hbase_lt : 1 + ((d + 1 : ℝ) / (d : ℝ)) * x < t ^ (d + 1) := by
    refine (mul_lt_mul_iff_left₀ hd_pos).mp ?_
    have h1 : x < (d : ℝ) * t ^ (d + 1) - (d : ℝ) - (d : ℝ) * x := by
      rw [htd] at hmul_lt; linarith [show (d : ℝ) * (1 + x) = (d : ℝ) + (d : ℝ) * x by ring]
    have h2 : (d : ℝ) * (1 + ((d + 1 : ℝ) / (d : ℝ)) * x) = (d : ℝ) + (d : ℝ) * x + x := by
      field_simp [hd_pos.ne']; ring
    linarith
  calc
    (1 + ((d + 1 : ℝ) / (d : ℝ)) * x) ^ d < (t ^ (d + 1)) ^ d :=
      pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
    _ = (1 + x) ^ (d + 1) := by rw [← pow_mul, mul_comm, pow_mul, htd]

/-- Dimension monotonicity of the `(1 / d)`-th root of the scaled `s = d` implicit function on
`(0, π)`: `((d + 1) * I_{d+1}(θ))^{1/(d+1)} < (d * I_d(θ))^{1/d}`. -/
theorem firstSubmodelImplicitEq_dim_rpow_strictAnti {d : ℕ} (hd : 1 ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ((d + 1 : ℝ) * firstSubmodelImplicitEq (d + 1) θ) ^ (1 / ((d + 1 : ℕ) : ℝ)) <
      ((d : ℝ) * firstSubmodelImplicitEq d θ) ^ (1 / (d : ℝ)) := by
  have hc_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set c : ℝ := Real.cos (θ / 2)
  set x : ℝ := c ^ 2
  have hx_pos : 0 < x := sq_pos_of_pos hc_pos
  have hx_lt1 : x < 1 := by linarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hsin_pos]
  let S : ℕ → ℝ := fun k ↦ ∫ t in (0 : ℝ)..1, (k : ℝ) * t ^ (k - 1) / (1 - x * t ^ 2)
  let rem : ℕ → ℝ → ℝ := fun k t ↦ (k : ℝ) * t ^ (k - 1) * (x * t ^ 2 / (1 - x * t ^ 2))
  have hS_pos : ∀ k : ℕ, 1 ≤ k → 0 < S k := fun k hk ↦ scaledKernel_int_pos hk hx_pos.le hx_lt1
  have hrem_cont : ∀ k : ℕ, ContinuousOn (rem k) (Set.Icc 0 1) := fun k ↦
    (continuousOn_const.mul (continuous_pow (k - 1)).continuousOn).mul
      ((continuousOn_const.mul (continuous_pow 2).continuousOn).div
        (continuousOn_const.sub (continuousOn_const.mul (continuous_pow 2).continuousOn))
        fun _ ht ↦ (scaledKernel_den_pos hx_pos.le hx_lt1 ht.1 ht.2).ne')
  have hrem_int : ∀ k : ℕ, IntervalIntegrable (rem k) volume 0 1 := fun k ↦
    ((hrem_cont k).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hS_sub_one : ∀ k : ℕ, 1 ≤ k → S k - 1 = ∫ t in (0 : ℝ)..1, rem k t := fun k hk ↦ by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1)) volume 0 1 :=
      (continuous_const.mul (continuous_pow (k - 1))).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) / (1 - x * t ^ 2))
        volume 0 1 := ((scaledKernel_cont k hx_pos.le hx_lt1).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    rw [show S k - 1 = (∫ t in (0 : ℝ)..1, (k : ℝ) * t ^ (k - 1) / (1 - x * t ^ 2)) -
        ∫ t in (0 : ℝ)..1, (k : ℝ) * t ^ (k - 1) by rw [integral_nat_mul_pow_pred hk],
      ← intervalIntegral.integral_sub h2 h1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only [rem]; field_simp [(scaledKernel_den_pos hx_pos.le hx_lt1 ht.1 ht.2).ne']; ring
  have hSd_gt_one : 1 < S d := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdh := scaledKernel_den_pos hx_pos.le hx_lt1 (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hpos_rem : 0 < S d - 1 := by
      rw [hS_sub_one d hd]
      exact intervalIntegral.integral_pos zero_lt_one (hrem_cont d) (fun t ht ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg ht.1.le _))
          (div_nonneg (mul_nonneg hx_pos.le (sq_nonneg t))
            (scaledKernel_den_pos hx_pos.le hx_lt1 ht.1.le ht.2).le))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp only [rem]; positivity⟩
    linarith
  have hS_ratio : S (d + 1) - 1 < ((d + 1 : ℝ) / (d : ℝ)) * (S d - 1) := by
    let hfn : ℝ → ℝ := fun t ↦ ((d + 1 : ℝ) / (d : ℝ)) * rem d t - rem (d + 1) t
    have hdiff_id : ∀ t : ℝ, hfn t =
        (d + 1 : ℝ) * (t ^ (d - 1) - t ^ d) * (x * t ^ 2 / (1 - x * t ^ 2)) := fun t ↦ by
      dsimp only [hfn, rem]; push_cast
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)]
    have hdiff_pos : 0 < ∫ t in (0 : ℝ)..1, hfn t :=
      intervalIntegral.integral_pos zero_lt_one
        ((continuousOn_const.mul (hrem_cont d)).sub (hrem_cont (d + 1)))
        (fun t ht ↦ by
          rw [hdiff_id]
          exact mul_nonneg (mul_nonneg (by positivity)
            (sub_nonneg.mpr (pow_le_pow_of_le_one ht.1.le ht.2 (Nat.sub_le d 1))))
            (div_nonneg (mul_nonneg hx_pos.le (sq_nonneg t))
              (scaledKernel_den_pos hx_pos.le hx_lt1 ht.1.le ht.2).le))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
          rw [hdiff_id]
          have hpow := pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (by omega : d - 1 < d)
          have hdh := scaledKernel_den_pos hx_pos.le hx_lt1 (t := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)
          positivity⟩
    have hdiff_eq : ((d + 1 : ℝ) / (d : ℝ)) * (S d - 1) - (S (d + 1) - 1) =
        ∫ t in (0 : ℝ)..1, hfn t := by
      rw [hS_sub_one d hd, hS_sub_one (d + 1) (by omega), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hrem_int d).const_mul _) (hrem_int (d + 1))]
    linarith
  have hS_pow_lt : S (d + 1) ^ d < S d ^ (d + 1) := calc
    S (d + 1) ^ d < (1 + ((d + 1 : ℝ) / (d : ℝ)) * (S d - 1)) ^ d :=
      pow_lt_pow_left₀ (by linarith) (hS_pos (d + 1) (by omega)).le (by omega)
    _ < (1 + (S d - 1)) ^ (d + 1) := weighted_amgm_pow_lt hd (sub_pos.mpr hSd_gt_one)
    _ = S d ^ (d + 1) := by ring_nf
  have hrpow_lt : S (d + 1) ^ (1 / ((d + 1 : ℕ) : ℝ)) < S d ^ (1 / (d : ℝ)) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hmul := Real.rpow_lt_rpow (pow_nonneg (hS_pos (d + 1) (by omega)).le d)
      hS_pow_lt (by positivity : 0 < 1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))
    rwa [show (S (d + 1) ^ d) ^ (1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) =
        S (d + 1) ^ (1 / ((d + 1 : ℕ) : ℝ)) by
        rw [← Real.rpow_natCast (S (d + 1)) d, ← Real.rpow_mul (hS_pos (d + 1) (by omega)).le]
        congr 1; field_simp [hd_pos.ne', hd1_pos.ne'],
      show (S d ^ (d + 1)) ^ (1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) = S d ^ (1 / (d : ℝ)) by
        rw [← Real.rpow_natCast (S d) (d + 1), ← Real.rpow_mul (hS_pos d hd).le]
        congr 1; push_cast; field_simp [hd_pos.ne', hd1_pos.ne']] at hmul
  have hid_k : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) * firstSubmodelImplicitEq k θ) ^ (1 / (k : ℝ)) = c * S k ^ (1 / (k : ℝ)) :=
    fun k hk ↦ by
      rw [firstSubmodelImplicitEq_eq_scaled_integral hk hθ0 hθpi.le,
        Real.mul_rpow (pow_nonneg hc_pos.le k) (hS_pos k hk).le, ← Real.rpow_natCast c k,
        ← Real.rpow_mul hc_pos.le, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one]
  calc
    ((d + 1 : ℝ) * firstSubmodelImplicitEq (d + 1) θ) ^ (1 / ((d + 1 : ℕ) : ℝ)) =
        (((d + 1 : ℕ) : ℝ) * firstSubmodelImplicitEq (d + 1) θ) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
      push_cast; rfl
    _ = c * S (d + 1) ^ (1 / ((d + 1 : ℕ) : ℝ)) := hid_k (d + 1) (by omega)
    _ < c * S d ^ (1 / (d : ℝ)) := mul_lt_mul_of_pos_left hrpow_lt hc_pos
    _ = ((d : ℝ) * firstSubmodelImplicitEq d θ) ^ (1 / (d : ℝ)) := (hid_k d hd).symm

/-- Strict monotonicity (antitone) of `firstSubmodelImplicitEq d` on `(0, π]` for `1 ≤ d`. -/
theorem strictAntiOn_firstSubmodelImplicitEq {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (firstSubmodelImplicitEq d) (Set.Ioc 0 Real.pi) := by
  have hIoo : StrictAntiOn (firstSubmodelImplicitEq d) (Set.Ioo 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) (fun θ hθ ↦
      (hasDerivAt_firstSubmodelImplicitEq hd hθ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
    rw [interior_Ioo] at hθ; rw [(hasDerivAt_firstSubmodelImplicitEq hd hθ).deriv, neg_lt_zero]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsin2_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    positivity
  intro θ₁ hθ₁ θ₂ hθ₂ h12
  rcases eq_or_lt_of_le hθ₂.2 with rfl | hθ₂pi
  · rw [show firstSubmodelImplicitEq d Real.pi = 0 by
      simp [firstSubmodelImplicitEq_apply, Real.cos_pi_div_two, zero_pow (by omega : d ≠ 0)]]
    have hc_pos : 0 < Real.cos (θ₁ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₁.1], by linarith⟩
    have hsin_pos : 0 < Real.sin (θ₁ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₁.1]) (by linarith [Real.pi_pos])
    have hx1 : Real.cos (θ₁ / 2) ^ 2 < 1 := by
      linarith [Real.sin_sq_add_cos_sq (θ₁ / 2), sq_pos_of_pos hsin_pos]
    exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hd)).mp (by
      rw [firstSubmodelImplicitEq_eq_scaled_integral hd hθ₁.1 h12.le]
      exact mul_pos (pow_pos hc_pos d) (scaledKernel_int_pos hd (sq_nonneg _) hx1))
  · exact hIoo ⟨hθ₁.1, h12.trans hθ₂pi⟩ ⟨hθ₁.1.trans h12, hθ₂pi⟩ h12

private lemma firstSubmodel_eqDim_profile_eq_rpow {d : ℕ} {γ₀ : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hξ_0 : ξ 0 = Real.pi)
    (hξ_cont0 : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ_diff : DifferentiableOn ℝ ξ (Set.Ioi 0))
    (hξ_range : ∀ r ∈ Set.Ioi 0, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioi 0, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γ₀ (d : ℝ) ξ r)
    {r : ℝ} (hr : 0 < r) :
    (d : ℝ) * firstSubmodelImplicitEq d (ξ r) = (r / Real.sqrt 2) ^ d := by
  obtain ⟨_, c'_d, hc'_d⟩ := firstSubmodelImplicitEq_const_of_bogomolnyiPm (σ := -1) hd hγ₀ hγ₀
    (hξ_diff.mono Set.Ioo_subset_Ioi_self) (fun t ht ↦ hξ_range t ht.1)
    (fun t ht ↦ hbog t ht.1) (a := 0) (b := r + 1)
  have hconst_mem : ∀ t ∈ Set.Ioo 0 (r + 1), firstSubmodelImplicitEq d (ξ t) -
      Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γ₀)) * (t / 2) ^ d = c'_d :=
    fun t ht ↦ by simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using hc'_d t ht
  have himp_lim : Tendsto (fun t ↦ firstSubmodelImplicitEq d (ξ t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_firstSubmodelImplicitEq_nhds_pi.comp
      (by rw [← hξ_0]; exact hξ_cont0.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
  have hrad_lim : Tendsto
      (fun t : ℝ ↦ Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γ₀)) * (t / 2) ^ d)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun t : ℝ ↦ Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γ₀)) * (t / 2) ^ d) 0 :=
      (((continuous_id.div_const 2).pow d).const_mul _).continuousAt
    simpa only [zero_div, zero_pow (by omega : d ≠ 0), mul_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hc'_eq : (0 : ℝ) = c'_d := tendsto_nhds_unique
    (by simpa only [sub_zero] using himp_lim.sub hrad_lim)
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < r + 1))
      fun t ht ↦ (hconst_mem t ht).symm))
  have hr_eq := sub_eq_zero.mp (hc'_eq ▸ hconst_mem r ⟨hr, by linarith⟩)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_2d : Real.sqrt ((2 : ℝ) ^ d) = Real.sqrt 2 ^ d := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) d), ← pow_mul, mul_comm d 2, pow_mul,
      Real.sq_sqrt (by norm_num)]
  have hsqrt_eq :
      Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γ₀)) = Real.sqrt 2 ^ d / (d : ℝ) := by
    rw [mul_div_mul_right _ _ hγ₀.ne', Real.sqrt_div (by positivity),
      Real.sqrt_sq hd_pos.le, hsqrt_2d]
  rw [hr_eq, hsqrt_eq, ← mul_assoc, mul_div_cancel₀ _ hd_pos.ne', ← mul_pow]
  congr 1
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [Real.sq_sqrt (by norm_num)]

/-- Dimension monotonicity of global critical (`s = d`) Skyrmion profiles with normalized couplings
`γ₀ = γ_d > 0` (`arXiv:2108.08694v3` line 343, Figure 3): `ξ_{d+1}(r) < ξ_d(r)` and `0 < ξ_{d+1}(r)`
for all `r > 0`, and `ξ_d` is strictly decreasing on `[0, ∞)`. -/
theorem firstSubmodel_eqDim_profile_strictAnti_dim {d : ℕ} {γ₀ : ℝ} {ξ₁ ξ₂ : ℝ → ℝ}
    (hd : 1 ≤ d) (hγ₀ : 0 < γ₀)
    (hξ₁_0 : ξ₁ 0 = Real.pi)
    (hξ₁_cont0 : ContinuousWithinAt ξ₁ (Set.Ici 0) 0)
    (hξ₁_diff : DifferentiableOn ℝ ξ₁ (Set.Ioi 0))
    (hξ₁_range : ∀ r ∈ Set.Ioi 0, ξ₁ r ∈ Set.Ioo 0 Real.pi)
    (hbog₁ : ∀ r ∈ Set.Ioi 0, IsFirstSubmodelBogomolnyiPm (-1) d 1 γ₀ γ₀ (d : ℝ) ξ₁ r)
    (hξ₂_0 : ξ₂ 0 = Real.pi)
    (hξ₂_cont0 : ContinuousWithinAt ξ₂ (Set.Ici 0) 0)
    (hξ₂_diff : DifferentiableOn ℝ ξ₂ (Set.Ioi 0))
    (hξ₂_range : ∀ r ∈ Set.Ioi 0, ξ₂ r ∈ Set.Ioo 0 Real.pi)
    (hbog₂ : ∀ r ∈ Set.Ioi 0,
      IsFirstSubmodelBogomolnyiPm (-1) (d + 1) 1 γ₀ γ₀ ((d + 1 : ℕ) : ℝ) ξ₂ r) :
    (∀ r > 0, ξ₂ r < ξ₁ r ∧ 0 < ξ₂ r) ∧ StrictAntiOn ξ₁ (Set.Ici 0) := by
  have hanti₁ := strictAntiOn_firstSubmodelImplicitEq hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlt_of_imp : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Set.Ioc 0 Real.pi → θ₂ ∈ Set.Ioc 0 Real.pi →
      firstSubmodelImplicitEq d θ₁ < firstSubmodelImplicitEq d θ₂ → θ₂ < θ₁ := fun h1 h2 hlt ↦
    not_le.mp fun hle ↦ not_le_of_gt hlt (hanti₁.antitoneOn h1 h2 hle)
  have hpi_eq : firstSubmodelImplicitEq d Real.pi = 0 := by
    simp [firstSubmodelImplicitEq_apply, Real.cos_pi_div_two, zero_pow (by omega : d ≠ 0)]
  have hrpow_id : ∀ (k : ℕ) (_ : 1 ≤ k) {y : ℝ}, 0 ≤ y → (y ^ k) ^ (1 / (k : ℝ)) = y :=
    fun k hk y hy ↦ by
      rw [← Real.rpow_natCast y k, ← Real.rpow_mul hy,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine ⟨fun r hr ↦ ⟨?_, (hξ₂_range r hr).1⟩, fun r₁ hr₁ r₂ hr₂ h12 ↦ ?_⟩
  · have h1 :=
      firstSubmodel_eqDim_profile_eq_rpow hd hγ₀ hξ₁_0 hξ₁_cont0 hξ₁_diff hξ₁_range hbog₁ hr
    have h2 := firstSubmodel_eqDim_profile_eq_rpow (by omega : 1 ≤ d + 1) hγ₀ hξ₂_0 hξ₂_cont0
      hξ₂_diff hξ₂_range hbog₂ hr
    have hr_nn : 0 ≤ r / Real.sqrt 2 := div_nonneg hr.le (Real.sqrt_nonneg 2)
    have hrpow1 : ((d : ℝ) * firstSubmodelImplicitEq d (ξ₁ r)) ^ (1 / (d : ℝ)) =
        r / Real.sqrt 2 := by rw [h1, hrpow_id d hd hr_nn]
    have hrpow2 : ((d + 1 : ℝ) * firstSubmodelImplicitEq (d + 1) (ξ₂ r)) ^
        (1 / ((d + 1 : ℕ) : ℝ)) = r / Real.sqrt 2 := by
      have h2' : (d + 1 : ℝ) * firstSubmodelImplicitEq (d + 1) (ξ₂ r) =
          (r / Real.sqrt 2) ^ (d + 1) := by simpa only [Nat.cast_add, Nat.cast_one] using h2
      rw [h2', hrpow_id (d + 1) (by omega) hr_nn]
    have hdim := firstSubmodelImplicitEq_dim_rpow_strictAnti hd
      (hξ₂_range r hr).1 (hξ₂_range r hr).2
    have hval1_pos : 0 < (d : ℝ) * firstSubmodelImplicitEq d (ξ₁ r) := by
      rw [h1]; exact pow_pos (div_pos hr (Real.sqrt_pos.mpr (by norm_num))) d
    have hval2_pos : 0 < (d : ℝ) * firstSubmodelImplicitEq d (ξ₂ r) := mul_pos hd_pos (by
      simpa only [hpi_eq] using
        hanti₁ ⟨(hξ₂_range r hr).1, (hξ₂_range r hr).2.le⟩ ⟨Real.pi_pos, le_rfl⟩
          (hξ₂_range r hr).2)
    have hmul_lt := (Real.rpow_lt_rpow_iff hval1_pos.le hval2_pos.le (by positivity)).mp
      (by linarith : ((d : ℝ) * firstSubmodelImplicitEq d (ξ₁ r)) ^ (1 / (d : ℝ)) <
        ((d : ℝ) * firstSubmodelImplicitEq d (ξ₂ r)) ^ (1 / (d : ℝ)))
    exact hlt_of_imp ⟨(hξ₁_range r hr).1, (hξ₁_range r hr).2.le⟩
      ⟨(hξ₂_range r hr).1, (hξ₂_range r hr).2.le⟩ (lt_of_mul_lt_mul_left hmul_lt hd_pos.le)
  · rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · rw [hξ₁_0]; exact (hξ₁_range r₂ h12).2
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans h12
      have he1 := firstSubmodel_eqDim_profile_eq_rpow hd hγ₀ hξ₁_0 hξ₁_cont0 hξ₁_diff hξ₁_range
        hbog₁ hr₁_pos
      have he2 := firstSubmodel_eqDim_profile_eq_rpow hd hγ₀ hξ₁_0 hξ₁_cont0 hξ₁_diff hξ₁_range
        hbog₁ hr₂_pos
      have hlt_pow : (r₁ / Real.sqrt 2) ^ d < (r₂ / Real.sqrt 2) ^ d :=
        pow_lt_pow_left₀ (div_lt_div_of_pos_right h12 (Real.sqrt_pos.mpr (by norm_num)))
          (div_nonneg hr₁_pos.le (Real.sqrt_nonneg 2)) (by omega)
      exact hlt_of_imp ⟨(hξ₁_range _ hr₁_pos).1, (hξ₁_range _ hr₁_pos).2.le⟩
        ⟨(hξ₁_range _ hr₂_pos).1, (hξ₁_range _ hr₂_pos).2.le⟩
        (lt_of_mul_lt_mul_left (by linarith : (d : ℝ) * firstSubmodelImplicitEq d (ξ₁ r₁) <
          (d : ℝ) * firstSubmodelImplicitEq d (ξ₁ r₂)) hd_pos.le)

end Papers.arxiv_2108_08694
