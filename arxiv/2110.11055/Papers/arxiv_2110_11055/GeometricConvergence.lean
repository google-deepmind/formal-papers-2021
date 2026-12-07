module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Piotrowski, Renato L. G. Cavalcante,
   "The fixed point iteration of positive concave mappings converges geometrically if a fixed
   point exists: implications to wireless systems", arXiv:2110.11055 (v6),
   https://arxiv.org/abs/2110.11055, DOI: https://doi.org/10.1109/TSP.2022.3207291. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11055.Defs
public import Papers.arxiv_2110_11055.AsymptoticSpectrum
public import Papers.arxiv_2110_11055.LocalContractivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Convergence of Positive Concave Mappings

Formalization of Sections 3.2 and 3.3 (`p19.tex`, lines 487–657) of Piotrowski and Cavalcante
(`arXiv:2110.11055v6`, DOI `10.1109/TSP.2022.3207291`) under standard Lean axioms:

1. **Proposition `conv` and the Thompson-to-Norm Bridge (`p19.tex:492–511`)**:
   `convergesGeometrically_iff_metric`, `convergesGeometrically_of_thompsonDist_le`, and
   `isThompsonContraction_convergesGeometrically`.
2. **Proposition `p1` (`p19.tex:514–538`)**:
   `local_thompsonContraction_convergesGeometrically` (both `0 < c` and `c = 0` branches),
   `isPositiveConcave_convergesGeometrically`, and
   `isPositiveConcave_convergesGeometrically_of_spectralRadius_lt_one`.
3. **Counterexample and Perturbation (`Ex renato_ex`, `Ex example.linear`, `Rem 611–613`)**:
   `fexFun`, `fexMap`, `gexFun`, `gexDeriv`, `gexDeriv2`, `gexMap`, `gexPerturbed`,
   `fexMap_properties`, `gexFun_hasDerivAt_and_concaveOn`, `gexMap_properties`,
   `gexPerturbed_properties`, and `exampleLinear_oneThousandth`.
4. **Spectral Radius Lower Bound and Consistency Remark (`Prop prop.linearc`, `Rem 648–657`)**:
   `iterate_sub_fixedPoint_lower_bound`, `nonlinearSpectralRadius_le_localContractionFactor`, and
   `localContractionFactor_consistency_remark`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2110_11055

/-! ### 1. Proposition `conv` and Thompson-to-Norm Bridge -/

section ThompsonToNorm

/-- Metric-space geometric convergence for `vectorNormMetricSpace hn` coincides with
`ConvergesGeometrically norm`. -/
theorem convergesGeometrically_iff_metric {ι : Type*}
    {norm : Seminorm ℝ (ι → ℝ)} (hn : IsVectorNorm norm)
    (seq : ℕ → ι → ℝ) (xStar : ι → ℝ) (c : ℝ) :
    @ConvergesGeometricallyMetric _ (vectorNormMetricSpace hn) seq xStar c ↔
      ConvergesGeometrically norm seq xStar c := by
  rw [@convergesGeometricallyMetric_iff _ (vectorNormMetricSpace hn), convergesGeometrically_iff]
  simp_rw [vectorNormMetricSpace_dist hn]

/-- **Thompson-to-norm geometric convergence bridge (`p19.tex:495–511`)**: any sequence in
`Metric.PosOrthant ι` satisfying `d_T(seq n, x*) ≤ c ^ n * d_T(seq 0, x*)` for `c ∈ [0, 1)`
converges geometrically to `x*` with factor `c` under any definite vector norm `norm`. -/
theorem convergesGeometrically_of_thompsonDist_le {ι : Type*} [Finite ι] [Nonempty ι]
    {seq : ℕ → ι → ℝ} (hseq : ∀ n, seq n ∈ Metric.PosOrthant ι)
    {xStar : ι → ℝ} (hxStar : xStar ∈ Metric.PosOrthant ι)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hdist : ∀ n : ℕ,
      Metric.thompsonDist (seq n) xStar ≤ c ^ n * Metric.thompsonDist (seq 0) xStar)
    (norm : Seminorm ℝ (ι → ℝ)) (hn : IsVectorNorm norm) :
    ConvergesGeometrically norm seq xStar c := by
  refine convergesGeometrically_iff.mpr ⟨hc, ?_⟩
  set d₀ : ℝ := Metric.thompsonDist (seq 0) xStar
  have hd₀_nonneg : 0 ≤ d₀ := Metric.thompsonDist_nonneg (hseq 0) hxStar
  have hcpow_le_one : ∀ n : ℕ, c ^ n ≤ 1 := fun n ↦ pow_le_one₀ hc.1 hc.2.le
  have hmem_ball : ∀ n : ℕ, seq n ∈ Metric.closedThompsonBall xStar d₀ := fun n ↦ by
    refine Metric.mem_closedThompsonBall_iff.mpr ⟨hseq n, ?_⟩
    rw [Metric.thompsonDist_comm]
    calc
      Metric.thompsonDist (seq n) xStar ≤ c ^ n * d₀ := hdist n
      _ ≤ 1 * d₀ := mul_le_mul_of_nonneg_right (hcpow_le_one n) hd₀_nonneg
      _ = d₀ := one_mul d₀
  have hxStar_ball : xStar ∈ Metric.closedThompsonBall xStar d₀ :=
    Metric.self_mem_closedThompsonBall hxStar hd₀_nonneg
  have hK_comp : IsCompact (Metric.closedThompsonBall xStar d₀) :=
    Metric.isCompact_closedThompsonBall hxStar d₀
  obtain ⟨u, _, hu_max⟩ :=
    hK_comp.exists_isMaxOn ⟨xStar, hxStar_ball⟩ (IsVectorNorm.continuous norm).continuousOn
  let b : ℝ := max (norm u) 1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hseq_bd : ∀ n : ℕ, norm (seq n) ≤ b := fun n ↦
    (hu_max (hmem_ball n)).trans (le_max_left _ _)
  have hxStar_bd : norm xStar ≤ b := (hu_max hxStar_ball).trans (le_max_left _ _)
  let s : ℝ := b * (1 + 2 * normalityConstant norm) * Real.exp d₀
  have hδ_nonneg : 0 ≤ normalityConstant norm :=
    le_trans zero_le_one (one_le_normalityConstant hn)
  have hs_pos : 0 < s := by
    have hfac : 0 < 1 + 2 * normalityConstant norm := by linarith
    exact mul_pos (mul_pos hb_pos hfac) (Real.exp_pos d₀)
  let γ : ℝ := if d₀ = 0 then 1 else s * d₀
  have hγ_pos : 0 < γ := by
    by_cases hd₀ : d₀ = 0
    · simp [γ, hd₀]
    · have hd₀_pos : 0 < d₀ := hd₀_nonneg.lt_of_ne' hd₀
      simpa [γ, hd₀] using mul_pos hs_pos hd₀_pos
  refine ⟨γ, hγ_pos, fun n _ ↦ ?_⟩
  have hL251 := seminorm_sub_le_of_thompsonDist hn (hseq n) hxStar (hseq_bd n) hxStar_bd
  have hcoef_nn : 0 ≤ b * (1 + 2 * normalityConstant norm) := by
    have : 0 ≤ 1 + 2 * normalityConstant norm := by linarith
    exact mul_nonneg hb_pos.le this
  have hstep1 : norm (seq n - xStar) ≤
      b * (1 + 2 * normalityConstant norm) * (Real.exp (c ^ n * d₀) - 1) := by
    refine hL251.trans (mul_le_mul_of_nonneg_left ?_ hcoef_nn)
    exact sub_le_sub_right (Real.exp_le_exp.mpr (hdist n)) 1
  let v : ℝ := Real.exp (c ^ n * d₀)
  have hv_pos : 0 < v := Real.exp_pos _
  have hcn_d₀_nn : 0 ≤ c ^ n * d₀ := mul_nonneg (pow_nonneg hc.1 n) hd₀_nonneg
  have hv_ge_one : 1 ≤ v := Real.one_le_exp hcn_d₀_nn
  have hinv_le_one : 0 ≤ 1 - v⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hv_ge_one)
  have hv_le_exp : v ≤ Real.exp d₀ := by
    refine Real.exp_le_exp.mpr ?_
    calc
      c ^ n * d₀ ≤ 1 * d₀ := mul_le_mul_of_nonneg_right (hcpow_le_one n) hd₀_nonneg
      _ = d₀ := one_mul d₀
  have hlog_ineq : 1 - v⁻¹ ≤ Real.log v := by
    have hle := Real.add_one_le_exp (-Real.log v)
    rw [Real.exp_neg, Real.exp_log hv_pos] at hle
    linarith
  have hv_factor : v - 1 = v * (1 - v⁻¹) := by
    field_simp [hv_pos.ne']
  have hstep2 : norm (seq n - xStar) ≤ s * (c ^ n * d₀) := by
    calc
      norm (seq n - xStar)
          ≤ b * (1 + 2 * normalityConstant norm) * (v - 1) := hstep1
      _ = b * (1 + 2 * normalityConstant norm) * v * (1 - v⁻¹) := by
          rw [hv_factor]; ring
      _ ≤ s * (1 - v⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ hinv_le_one
          exact mul_le_mul_of_nonneg_left hv_le_exp hcoef_nn
      _ ≤ s * Real.log v := mul_le_mul_of_nonneg_left hlog_ineq hs_pos.le
      _ = s * (c ^ n * d₀) := by simp [v]
  have hs_le : s * d₀ ≤ γ := by
    by_cases hd₀ : d₀ = 0
    · simp [γ, hd₀]
    · simp [γ, hd₀]
  calc
    norm (seq n - xStar) ≤ (s * d₀) * c ^ n := by linarith [hstep2]
    _ ≤ γ * c ^ n := mul_le_mul_of_nonneg_right hs_le (pow_nonneg hc.1 n)

/-- **Proposition `conv` (`p19.tex:492–511`)**: the fixed-point iteration of a global Thompson
contraction `f : PosOrthant ι → PosOrthant ι` with factor `c ∈ [0, 1)` converges geometrically to
its fixed point `xStar` with factor `c` under any definite vector norm `norm`. -/
theorem isThompsonContraction_convergesGeometrically {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hf_maps : MapsTo f (Metric.PosOrthant ι) (Metric.PosOrthant ι))
    (hf : IsThompsonContraction f c)
    {xStar : ι → ℝ} (hxStar : xStar ∈ Metric.PosOrthant ι) (hfix : f xStar = xStar)
    {x₁ : ι → ℝ} (hx₁ : x₁ ∈ Metric.PosOrthant ι)
    (norm : Seminorm ℝ (ι → ℝ)) (hn : IsVectorNorm norm) :
    ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar c := by
  obtain ⟨yStar, _, hyStar_uniq, hconv⟩ := hf.banach_fixedPoint hf_maps
  have hEq : xStar = yStar.val := hyStar_uniq xStar hxStar hfix
  obtain ⟨_, _, hpow_le, _, _⟩ := hconv x₁ hx₁
  have hc : c ∈ Set.Ico (0 : ℝ) 1 := (isThompsonContraction_iff.mp hf).1
  refine convergesGeometrically_of_thompsonDist_le
    (fun n ↦ iterate_mem_posOrthant hf_maps hx₁ n) hxStar hc ?_ norm hn
  intro n
  simpa [← hEq] using hpow_le n

end ThompsonToNorm

/-! ### 2. Proposition `p1` (`p19.tex:514–538`) -/

section PropositionP1

/-- Local-to-global geometric convergence for a continuous standard interference mapping that is a
local Thompson contraction on a neighborhood `U ⊆ PosOrthant ι` of its fixed point `xStar`
(`Prop p1`, proof lines `p19.tex:518–538`), covering both `0 < c` and `c = 0`. -/
theorem local_thompsonContraction_convergesGeometrically {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsStandardInterference f)
    (_hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    {xStar : ι → ℝ} (hxStar_nn : xStar ∈ OrthantMonotone.nonnegOrthant ι)
    (hfix : f xStar = xStar) {U : Set (ι → ℝ)} (hU_sub : U ⊆ Metric.PosOrthant ι)
    (hU_nhds : U ∈ 𝓝 xStar) {c : ℝ} (hcontr : IsLocalThompsonContraction f U c)
    {x₁ : ι → ℝ} (hx₁ : x₁ ∈ OrthantMonotone.nonnegOrthant ι)
    (norm : Seminorm ℝ (ι → ℝ)) (hn : IsVectorNorm norm) :
    (0 < c → ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar c) ∧
      (c = 0 → ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar v) := by
  have hxStar_U : xStar ∈ U := mem_of_mem_nhds hU_nhds
  have hxStar_pos : xStar ∈ Metric.PosOrthant ι := hU_sub hxStar_U
  have htend_pi : Tendsto (fun n ↦ piNormSeminorm ι (f^[n] x₁ - xStar)) atTop (𝓝 0) :=
    iterate_tendsto_seminorm_of_isFixedPt hf hxStar_nn hfix hx₁ (piNormSeminorm ι)
  have htend : Tendsto (fun n ↦ f^[n] x₁) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [piNormSeminorm_apply] using htend_pi
  obtain ⟨N, hN⟩ := (htend.eventually hU_nhds).exists_forall_of_atTop
  let n₀ : ℕ := max N 1
  have hn₀_pos : 1 ≤ n₀ := le_max_right N 1
  have hmem_U : ∀ n : ℕ, n₀ ≤ n → f^[n] x₁ ∈ U := fun n hn_ge ↦
    hN n (le_trans (le_max_left N 1) hn_ge)
  let y : ℕ → ι → ℝ := fun k ↦ f^[k + n₀] x₁
  have hy_U : ∀ k : ℕ, y k ∈ U := fun k ↦ hmem_U (k + n₀) (Nat.le_add_left n₀ k)
  have hy_pos : ∀ k : ℕ, y k ∈ Metric.PosOrthant ι := fun k ↦ hU_sub (hy_U k)
  have hcontr_props := isLocalThompsonContraction_iff.mp hcontr
  have hc_mem : c ∈ Set.Ico (0 : ℝ) 1 := hcontr_props.1
  have hdist_y : ∀ k : ℕ,
      Metric.thompsonDist (y k) xStar ≤ c ^ k * Metric.thompsonDist (y 0) xStar := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : y (k + 1) = f (y k) := by
        dsimp [y]
        rw [add_assoc, add_comm 1 n₀, ← add_assoc, Function.iterate_succ_apply']
      have hloc := hcontr_props.2 (y k) (hy_U k) xStar hxStar_U
      rw [← hstep, hfix] at hloc
      calc
        Metric.thompsonDist (y (k + 1)) xStar
            ≤ c * Metric.thompsonDist (y k) xStar := hloc
        _ ≤ c * (c ^ k * Metric.thompsonDist (y 0) xStar) :=
            mul_le_mul_of_nonneg_left ih hc_mem.1
        _ = c ^ (k + 1) * Metric.thompsonDist (y 0) xStar := by ring
  let s_pref : Finset ℕ := Finset.Icc 1 n₀
  have hs_ne : s_pref.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn₀_pos⟩⟩
  let η : ℝ := s_pref.sup' hs_ne (fun n ↦ norm (f^[n] x₁ - xStar))
  have hη_le : ∀ n : ℕ, 1 ≤ n → n ≤ n₀ → norm (f^[n] x₁ - xStar) ≤ η := fun n hn1 hn2 ↦
    Finset.le_sup' (fun m ↦ norm (f^[m] x₁ - xStar)) (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)
  have hη_nn : 0 ≤ η :=
    le_trans (apply_nonneg norm (f^[1] x₁ - xStar)) (hη_le 1 le_rfl hn₀_pos)
  constructor
  · intro hc_pos
    have hy_conv : ConvergesGeometrically norm y xStar c :=
      convergesGeometrically_of_thompsonDist_le hy_pos hxStar_pos hc_mem hdist_y norm hn
    obtain ⟨_, γ_y, hγ_y_pos, hγ_y⟩ := convergesGeometrically_iff.mp hy_conv
    have hcn₀_pos : 0 < c ^ n₀ := pow_pos hc_pos n₀
    let γ : ℝ := max (η / c ^ n₀) (γ_y / c ^ n₀)
    have hγ_pos : 0 < γ :=
      lt_of_lt_of_le (div_pos hγ_y_pos hcn₀_pos) (le_max_right _ _)
    refine convergesGeometrically_iff.mpr ⟨hc_mem, γ, hγ_pos, fun n hn1 ↦ ?_⟩
    by_cases hle : n ≤ n₀
    · have hpow_le : c ^ n₀ ≤ c ^ n := pow_le_pow_of_le_one hc_pos.le hc_mem.2.le hle
      have h1 : norm (f^[n] x₁ - xStar) ≤ η := hη_le n hn1 hle
      have h2 : η ≤ (η / c ^ n₀) * c ^ n := by
        calc
          η = (η / c ^ n₀) * c ^ n₀ := by field_simp [hcn₀_pos.ne']
          _ ≤ (η / c ^ n₀) * c ^ n :=
              mul_le_mul_of_nonneg_left hpow_le (div_nonneg hη_nn hcn₀_pos.le)
      have h3 : (η / c ^ n₀) * c ^ n ≤ γ * c ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hc_pos.le n)
      exact h1.trans (h2.trans h3)
    · have hgt : n₀ < n := Nat.lt_of_not_ge hle
      let k : ℕ := n - n₀
      have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hgt
      have hkn : k + n₀ = n := Nat.sub_add_cancel hgt.le
      have hyk_eq : y k = f^[n] x₁ := by
        dsimp [y]
        rw [hkn]
      have hbd := hγ_y k hk1
      rw [hyk_eq] at hbd
      have hpow_eq : c ^ k = c ^ n / c ^ n₀ := by
        rw [eq_div_iff hcn₀_pos.ne', ← pow_add, hkn]
      rw [hpow_eq] at hbd
      have h2 : γ_y * (c ^ n / c ^ n₀) = (γ_y / c ^ n₀) * c ^ n := by ring
      rw [h2] at hbd
      have h3 : (γ_y / c ^ n₀) * c ^ n ≤ γ * c ^ n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hc_pos.le n)
      exact hbd.trans h3
  · rintro rfl v hv
    have hv_mem : v ∈ Set.Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hvn₀_pos : 0 < v ^ n₀ := pow_pos hv.1 n₀
    let γ : ℝ := max (η / v ^ n₀) 1
    have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine convergesGeometrically_iff.mpr ⟨hv_mem, γ, hγ_pos, fun n hn1 ↦ ?_⟩
    by_cases hle : n ≤ n₀
    · have hpow_le : v ^ n₀ ≤ v ^ n := pow_le_pow_of_le_one hv.1.le hv.2.le hle
      have h1 : norm (f^[n] x₁ - xStar) ≤ η := hη_le n hn1 hle
      have h2 : η ≤ (η / v ^ n₀) * v ^ n := by
        calc
          η = (η / v ^ n₀) * v ^ n₀ := by field_simp [hvn₀_pos.ne']
          _ ≤ (η / v ^ n₀) * v ^ n :=
              mul_le_mul_of_nonneg_left hpow_le (div_nonneg hη_nn hvn₀_pos.le)
      have h3 : (η / v ^ n₀) * v ^ n ≤ γ * v ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hv.1.le n)
      exact h1.trans (h2.trans h3)
    · have hgt : n₀ < n := Nat.lt_of_not_ge hle
      let k : ℕ := n - n₀
      have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hgt
      have hkn : k + n₀ = n := Nat.sub_add_cancel hgt.le
      have hdist0 : Metric.thompsonDist (y k) xStar ≤ 0 := by
        have h := hdist_y k
        have hzero : (0 : ℝ) ^ k = 0 := zero_pow (Nat.ne_of_gt hk1)
        rwa [hzero, zero_mul] at h
      have hdist_eq0 : Metric.thompsonDist (y k) xStar = 0 :=
        le_antisymm hdist0 (Metric.thompsonDist_nonneg (hy_pos k) hxStar_pos)
      have hyk_eq_xStar : y k = xStar :=
        (Metric.thompsonDist_eq_zero_iff (hy_pos k) hxStar_pos).mp hdist_eq0
      have hfn_eq : f^[n] x₁ = xStar := by
        have hyk_eq : y k = f^[n] x₁ := by
          dsimp [y]
          rw [hkn]
        rwa [← hyk_eq]
      rw [hfn_eq, sub_self, map_zero]
      exact mul_nonneg hγ_pos.le (pow_nonneg hv.1.le n)

/-- **Proposition `p1` (`p19.tex:514–538`)**: if `f` is continuous and positive concave on
`nonnegOrthant ι` with a fixed point `xStar`, then there exists `c ∈ (0, 1)` such that for every
starting point `x₁ ∈ nonnegOrthant ι` and every definite vector norm `norm`, the fixed-point
iteration `n ↦ f^[n] x₁` converges geometrically to `xStar` with factor `c`. -/
theorem isPositiveConcave_convergesGeometrically {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    {xStar : ι → ℝ} (hxStar_nn : xStar ∈ OrthantMonotone.nonnegOrthant ι)
    (hfix : f xStar = xStar) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x₁ ∈ OrthantMonotone.nonnegOrthant ι,
        ∀ (norm : Seminorm ℝ (ι → ℝ)), IsVectorNorm norm →
          ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar c := by
  have := Fintype.ofFinite ι
  have hxStar_pos : xStar ∈ Metric.PosOrthant ι := fun i ↦ by
    rw [← congrFun hfix i]
    exact hf.pos xStar hxStar_nn i
  let U : Set (ι → ℝ) := Metric.closedThompsonBall xStar 1
  have hU_comp : IsCompact U := Metric.isCompact_closedThompsonBall hxStar_pos 1
  have hU_sub : U ⊆ Metric.PosOrthant ι := fun x hx ↦
    (Metric.mem_closedThompsonBall_iff.mp hx).1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.exists_thompsonDist_lt_of_dist_lt hxStar_pos zero_lt_one
  have hball_sub : Metric.ball xStar δ ⊆ U := fun x hx ↦ by
    obtain ⟨hx_pos, hx_lt⟩ := hδ_sub x (Metric.mem_ball.mp hx)
    refine Metric.mem_closedThompsonBall_iff.mpr ⟨hx_pos, ?_⟩
    rw [Metric.thompsonDist_comm]
    exact hx_lt.le
  have hU_nhds : U ∈ 𝓝 xStar :=
    Filter.mem_of_superset (Metric.ball_mem_nhds xStar hδ_pos) hball_sub
  have hU_open : ∃ V : Set (ι → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U :=
    ⟨Metric.ball xStar δ, Metric.isOpen_ball, ⟨xStar, Metric.mem_ball_self hδ_pos⟩, hball_sub⟩
  obtain ⟨c, hc_Ioo, hcontr⟩ :=
    IsPositiveConcave.isLocalThompsonContraction hf hf_cont hU_comp hU_sub hU_open
  refine ⟨c, hc_Ioo, fun x₁ hx₁ norm hn ↦ ?_⟩
  exact (local_thompsonContraction_convergesGeometrically hf.isStandardInterference hf_cont
    hxStar_nn hfix hU_sub hU_nhds hcontr hx₁ norm hn).1 hc_Ioo.1

/-- Spectral-radius version of Proposition `p1`: if `f` is continuous and positive concave on
`nonnegOrthant ι` with `nonlinearSpectralRadius f < 1`, then `f` admits a unique fixed point
`xStar ∈ PosOrthant ι` and converges geometrically to `xStar` from every `x₁ ∈ nonnegOrthant ι`
in every definite vector norm. -/
theorem isPositiveConcave_convergesGeometrically_of_spectralRadius_lt_one
    {ι : Type*} [Finite ι] [Nonempty ι] {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    (hrho : nonlinearSpectralRadius f < 1) :
    ∃ xStar ∈ Metric.PosOrthant ι,
      f xStar = xStar ∧
        (∀ y ∈ OrthantMonotone.nonnegOrthant ι, f y = y → y = xStar) ∧
        ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x₁ ∈ OrthantMonotone.nonnegOrthant ι,
            ∀ (norm : Seminorm ℝ (ι → ℝ)), IsVectorNorm norm →
              ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar c := by
  have := Fintype.ofFinite ι
  have hsi := hf.isStandardInterference
  obtain ⟨xStar, hxStar_nn, hfix⟩ :=
    (exists_fixedPoint_iff_nonlinearSpectralRadius_lt_one hsi hf_cont).mpr hrho
  have hxStar_pos : xStar ∈ Metric.PosOrthant ι := fun i ↦ by
    rw [← congrFun hfix i]
    exact hf.pos xStar hxStar_nn i
  refine ⟨xStar, hxStar_pos, hfix, fun y hy hfy ↦ fixedPoint_unique hsi hy hxStar_nn hfy hfix, ?_⟩
  exact isPositiveConcave_convergesGeometrically hf hf_cont hxStar_nn hfix

end PropositionP1

/-! ### 3. Counterexample and Perturbation (`Ex renato_ex`, `Ex example.linear`, `Rem 611–613`) -/

section Counterexample

/-- Scalar logistic map `t ↦ 4 / (1 + exp (2 - t))` (`Ex renato_ex`, `p19.tex:578`). -/
noncomputable def fexFun (t : ℝ) : ℝ :=
  4 / (1 + Real.exp (2 - t))

/-- Definitional expansion of `fexFun`. -/
theorem fexFun_def : fexFun = fun t : ℝ ↦ 4 / (1 + Real.exp (2 - t)) := by
  ext t; rw [fexFun]

/-- Pointwise evaluation of `fexFun`. -/
@[simp]
theorem fexFun_apply (t : ℝ) : fexFun t = 4 / (1 + Real.exp (2 - t)) := by
  rw [fexFun]

/-- One-dimensional map `x ↦ (fun _ ↦ fexFun (x 0))` on `Fin 1 → ℝ` (`Ex renato_ex`). -/
noncomputable def fexMap (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ fexFun (x 0)

/-- Definitional expansion of `fexMap`. -/
theorem fexMap_def : fexMap = fun x _ ↦ fexFun (x 0) := by
  ext x i; rw [fexMap]

/-- Coordinatewise evaluation of `fexMap`. -/
@[simp]
theorem fexMap_apply (x : Fin 1 → ℝ) (i : Fin 1) : fexMap x i = fexFun (x 0) := by
  rw [fexMap]

/-- Piecewise scalar map `g` (`eq.g`, `p19.tex:581–585`) matching `id` on `(-∞, 2]` and
`fexFun` on `(2, ∞)`. -/
noncomputable def gexFun (t : ℝ) : ℝ :=
  if t ≤ 2 then t else fexFun t

/-- Definitional expansion of `gexFun`. -/
theorem gexFun_def : gexFun = fun t : ℝ ↦ if t ≤ 2 then t else fexFun t := by
  ext t; rw [gexFun]

/-- Pointwise evaluation of `gexFun`. -/
@[simp]
theorem gexFun_apply (t : ℝ) : gexFun t = if t ≤ 2 then t else fexFun t := by
  rw [gexFun]

/-- First derivative of `gexFun` (`p19.tex:589–593`). -/
noncomputable def gexDeriv (t : ℝ) : ℝ :=
  if t ≤ 2 then 1 else 4 * Real.exp (2 + t) / (Real.exp 2 + Real.exp t) ^ 2

/-- Definitional expansion of `gexDeriv`. -/
theorem gexDeriv_def :
    gexDeriv = fun t : ℝ ↦
      if t ≤ 2 then 1 else 4 * Real.exp (2 + t) / (Real.exp 2 + Real.exp t) ^ 2 := by
  ext t; rw [gexDeriv]

/-- Pointwise evaluation of `gexDeriv`. -/
@[simp]
theorem gexDeriv_apply (t : ℝ) :
    gexDeriv t =
      if t ≤ 2 then 1 else 4 * Real.exp (2 + t) / (Real.exp 2 + Real.exp t) ^ 2 := by
  rw [gexDeriv]

/-- Second derivative of `gexFun` (`p19.tex:597–601`). -/
noncomputable def gexDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 2 then 0 else
    4 * Real.exp (2 + t) * (Real.exp 2 - Real.exp t) / (Real.exp 2 + Real.exp t) ^ 3

/-- Definitional expansion of `gexDeriv2`. -/
theorem gexDeriv2_def :
    gexDeriv2 = fun t : ℝ ↦
      if t ≤ 2 then 0 else
        4 * Real.exp (2 + t) * (Real.exp 2 - Real.exp t) / (Real.exp 2 + Real.exp t) ^ 3 := by
  ext t; rw [gexDeriv2]

/-- Pointwise evaluation of `gexDeriv2`. -/
@[simp]
theorem gexDeriv2_apply (t : ℝ) :
    gexDeriv2 t =
      if t ≤ 2 then 0 else
        4 * Real.exp (2 + t) * (Real.exp 2 - Real.exp t) / (Real.exp 2 + Real.exp t) ^ 3 := by
  rw [gexDeriv2]

/-- Nonnegative concave counterexample map `g` on `Fin 1 → ℝ` (`Ex renato_ex`, `eq.g`). -/
noncomputable def gexMap (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ gexFun (x 0)

/-- Definitional expansion of `gexMap`. -/
theorem gexMap_def : gexMap = fun x _ ↦ gexFun (x 0) := by
  ext x i; rw [gexMap]

/-- Coordinatewise evaluation of `gexMap`. -/
@[simp]
theorem gexMap_apply (x : Fin 1 → ℝ) (i : Fin 1) : gexMap x i = gexFun (x 0) := by
  rw [gexMap]

/-- Constant-perturbed positive concave map `g + ε` (`Ex example.linear`, `p19.tex:606–613`). -/
noncomputable def gexPerturbed (ε : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  gexMap x + fun _ ↦ ε

/-- Definitional expansion of `gexPerturbed`. -/
theorem gexPerturbed_def (ε : ℝ) : gexPerturbed ε = fun x ↦ gexMap x + fun _ ↦ ε := by
  ext x i; rw [gexPerturbed, Pi.add_apply, gexMap_apply]

/-- Coordinatewise evaluation of `gexPerturbed`. -/
@[simp]
theorem gexPerturbed_apply (ε : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    gexPerturbed ε x i = gexFun (x 0) + ε := by
  rw [gexPerturbed, Pi.add_apply, gexMap_apply]

private noncomputable def fexDeriv (t : ℝ) : ℝ :=
  4 * Real.exp (2 + t) / (Real.exp 2 + Real.exp t) ^ 2

private noncomputable def fexDeriv2 (t : ℝ) : ℝ :=
  4 * Real.exp (2 + t) * (Real.exp 2 - Real.exp t) / (Real.exp 2 + Real.exp t) ^ 3

private lemma fexFun_pos (t : ℝ) : 0 < fexFun t := by
  rw [fexFun_apply]
  exact div_pos (by norm_num) (by positivity)

private lemma fexFun_strictMono : StrictMono fexFun := by
  intro a b hab
  rw [fexFun_apply, fexFun_apply]
  have hden_pos : 0 < 1 + Real.exp (2 - b) := by positivity
  have hexp_lt : Real.exp (2 - b) < Real.exp (2 - a) := Real.exp_lt_exp.mpr (by linarith)
  exact div_lt_div_of_pos_left (by norm_num) hden_pos (by linarith)

private lemma fexFun_two : fexFun 2 = 2 := by
  rw [fexFun_apply]
  norm_num

private lemma fexDeriv_two : fexDeriv 2 = 1 := by
  dsimp [fexDeriv]
  have h4 : Real.exp (2 + 2) = Real.exp 2 * Real.exp 2 := Real.exp_add 2 2
  have hpos : 0 < Real.exp 2 := Real.exp_pos 2
  rw [h4]
  field_simp [hpos.ne']
  ring

private lemma fexDeriv2_two : fexDeriv2 2 = 0 := by
  simp [fexDeriv2]

private lemma hasDerivAt_fexFun (t : ℝ) : HasDerivAt fexFun (fexDeriv t) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := (hasDerivAt_id t).const_sub 2
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 - s)) (Real.exp (2 - t) * (-1)) t :=
    h2t.exp
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (2 - s)) (Real.exp (2 - t) * (-1)) t :=
    hexp.const_add 1
  have hne : 1 + Real.exp (2 - t) ≠ 0 := by positivity
  have hq : HasDerivAt (fun s : ℝ ↦ 4 / (1 + Real.exp (2 - s)))
      ((0 * (1 + Real.exp (2 - t)) - 4 * (Real.exp (2 - t) * (-1))) /
        (1 + Real.exp (2 - t)) ^ 2) t :=
    (hasDerivAt_const t (4 : ℝ)).fun_div hden hne
  have hder_eq :
      (0 * (1 + Real.exp (2 - t)) - 4 * (Real.exp (2 - t) * (-1))) /
          (1 + Real.exp (2 - t)) ^ 2 = fexDeriv t := by
    dsimp [fexDeriv]
    have hnum_lhs :
        (0 * (1 + Real.exp (2 - t)) - 4 * (Real.exp (2 - t) * (-1))) /
            (1 + Real.exp (2 - t)) ^ 2 =
          4 * Real.exp (2 - t) / (1 + Real.exp (2 - t)) ^ 2 := by ring
    rw [hnum_lhs]
    have hden2_ne : Real.exp 2 + Real.exp t ≠ 0 := by positivity
    have h2mt : Real.exp (2 - t) * Real.exp t = Real.exp 2 := by
      rw [← Real.exp_add, sub_add_cancel]
    have hfac : (1 + Real.exp (2 - t)) * Real.exp t = Real.exp 2 + Real.exp t := by
      rw [add_mul, one_mul, h2mt, add_comm]
    have h2pt : Real.exp (2 + t) = Real.exp 2 * Real.exp t := Real.exp_add 2 t
    rw [div_eq_div_iff (pow_ne_zero 2 hne) (pow_ne_zero 2 hden2_ne), ← hfac, h2pt, ← h2mt]
    ring
  rw [hder_eq] at hq
  rwa [← fexFun_def] at hq

private lemma hasDerivAt_fexDeriv (t : ℝ) : HasDerivAt fexDeriv (fexDeriv2 t) t := by
  have h2pt : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := (hasDerivAt_id t).const_add 2
  have hnum : HasDerivAt (fun s : ℝ ↦ 4 * Real.exp (2 + s)) (4 * (Real.exp (2 + t) * 1)) t :=
    (h2pt.exp).const_mul 4
  have hsum : HasDerivAt (fun s : ℝ ↦ Real.exp 2 + Real.exp s) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add (Real.exp 2)
  have hden : HasDerivAt (fun s : ℝ ↦ (Real.exp 2 + Real.exp s) ^ 2)
      (2 * (Real.exp 2 + Real.exp t) ^ (2 - 1) * Real.exp t) t :=
    hsum.fun_pow 2
  have hden_ne : (Real.exp 2 + Real.exp t) ^ 2 ≠ 0 := by positivity
  have hq : HasDerivAt
      (fun s : ℝ ↦ 4 * Real.exp (2 + s) / (Real.exp 2 + Real.exp s) ^ 2)
      ((4 * (Real.exp (2 + t) * 1) * (Real.exp 2 + Real.exp t) ^ 2 -
          4 * Real.exp (2 + t) * (2 * (Real.exp 2 + Real.exp t) ^ (2 - 1) * Real.exp t)) /
        ((Real.exp 2 + Real.exp t) ^ 2) ^ 2) t :=
    hnum.fun_div hden hden_ne
  have hsum_ne : Real.exp 2 + Real.exp t ≠ 0 := by positivity
  have hder_eq :
      (4 * (Real.exp (2 + t) * 1) * (Real.exp 2 + Real.exp t) ^ 2 -
          4 * Real.exp (2 + t) * (2 * (Real.exp 2 + Real.exp t) ^ (2 - 1) * Real.exp t)) /
        ((Real.exp 2 + Real.exp t) ^ 2) ^ 2 = fexDeriv2 t := by
    dsimp [fexDeriv2]
    norm_num
    rw [div_eq_div_iff (pow_ne_zero 2 hden_ne) (pow_ne_zero 3 hsum_ne)]
    ring
  rw [hder_eq] at hq
  have hfex_eq :
      (fun s : ℝ ↦ 4 * Real.exp (2 + s) / (Real.exp 2 + Real.exp s) ^ 2) = fexDeriv := rfl
  rwa [hfex_eq] at hq

private lemma fexFun_div_strictAntiOn_Ioi :
    StrictAntiOn (fun t : ℝ ↦ fexFun t / t) (Set.Ioi 0) := by
  let φ : ℝ → ℝ := fun t ↦ fexFun t / t
  have hderiv_φ : ∀ {t : ℝ}, 0 < t →
      HasDerivAt φ (4 * ((t - 1) * Real.exp (2 - t) - 1) /
        (t ^ 2 * (1 + Real.exp (2 - t)) ^ 2)) t := by
    intro t ht
    have h2t : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := (hasDerivAt_id t).const_sub 2
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (2 - s)) (Real.exp (2 - t) * (-1)) t :=
      (h2t.exp).const_add 1
    have hne1 : 1 + Real.exp (2 - t) ≠ 0 := by positivity
    have hf_der : HasDerivAt fexFun (4 * Real.exp (2 - t) / (1 + Real.exp (2 - t)) ^ 2) t := by
      have hq := (hasDerivAt_const t (4 : ℝ)).fun_div hden hne1
      have heq : (0 * (1 + Real.exp (2 - t)) - 4 * (Real.exp (2 - t) * (-1))) /
          (1 + Real.exp (2 - t)) ^ 2 =
          4 * Real.exp (2 - t) / (1 + Real.exp (2 - t)) ^ 2 := by ring
      rw [heq] at hq
      rwa [← fexFun_def] at hq
    have hφ := hf_der.fun_div (hasDerivAt_id t) ht.ne'
    dsimp only [id_eq] at hφ
    have heq : (4 * Real.exp (2 - t) / (1 + Real.exp (2 - t)) ^ 2 * t - fexFun t * 1) / t ^ 2 =
        4 * ((t - 1) * Real.exp (2 - t) - 1) / (t ^ 2 * (1 + Real.exp (2 - t)) ^ 2) := by
      rw [fexFun_apply]
      field_simp [ht.ne', hne1]
      ring
    rwa [heq] at hφ
  have hderiv_neg : ∀ {t : ℝ}, 0 < t → t ≠ 2 →
      4 * ((t - 1) * Real.exp (2 - t) - 1) / (t ^ 2 * (1 + Real.exp (2 - t)) ^ 2) < 0 := by
    intro t ht hne
    have hsub_ne : t - 2 ≠ 0 := sub_ne_zero.mpr hne
    have hlt := Real.add_one_lt_exp hsub_ne
    have hexp_pos : 0 < Real.exp (2 - t) := Real.exp_pos (2 - t)
    have hmul := mul_lt_mul_of_pos_right hlt hexp_pos
    have hcancel : Real.exp (t - 2) * Real.exp (2 - t) = 1 := by
      rw [← Real.exp_add, show t - 2 + (2 - t) = 0 by ring, Real.exp_zero]
    rw [hcancel] at hmul
    have hnum_neg : 4 * ((t - 1) * Real.exp (2 - t) - 1) < 0 := by linarith
    have hden_pos : 0 < t ^ 2 * (1 + Real.exp (2 - t)) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hno2 : ∀ {a b : ℝ}, 0 < a → a < b → (2 ∉ Set.Ioo a b) → φ b < φ a := by
    intro a b ha hab h2
    have hcont : ContinuousOn φ (Set.Icc a b) := fun t ht ↦
      (hderiv_φ (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a b,
        HasDerivAt φ (4 * ((t - 1) * Real.exp (2 - t) - 1) /
          (t ^ 2 * (1 + Real.exp (2 - t)) ^ 2)) t := fun t ht ↦
      hderiv_φ (ha.trans ht.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hab hcont hdiff
    have hξ_ne : ξ ≠ 2 := fun hEq ↦ h2 (hEq ▸ hξ)
    have hneg := hderiv_neg (ha.trans hξ.1) hξ_ne
    rw [hslope] at hneg
    have hba : 0 < b - a := sub_pos.mpr hab
    have := (div_neg_iff.mp hneg).resolve_left (fun h ↦ by linarith [h.2])
    linarith [this.1]
  intro a ha b hb hab
  by_cases h2 : (2 : ℝ) ∈ Set.Ioo a b
  · have ha2 : (2 : ℝ) ∉ Set.Ioo a 2 := fun h ↦ absurd h.2 (lt_irrefl 2)
    have h2b : (2 : ℝ) ∉ Set.Ioo 2 b := fun h ↦ absurd h.1 (lt_irrefl 2)
    exact (hno2 (by norm_num : (0 : ℝ) < 2) h2.2 h2b).trans (hno2 ha h2.1 ha2)
  · exact hno2 ha hab h2

private lemma fexFun_lt_of_two_lt {t : ℝ} (ht : 2 < t) : fexFun t < t := by
  have ht_pos : 0 < t := by linarith
  have hanti := fexFun_div_strictAntiOn_Ioi (by norm_num : (0 : ℝ) < 2) ht_pos ht
  dsimp only at hanti
  rw [fexFun_two] at hanti
  have h1 : fexFun t / t < 1 := by norm_num at hanti; exact hanti
  exact (div_lt_one ht_pos).mp h1

private lemma lt_fexFun_of_lt_two {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) : t < fexFun t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · exact fexFun_pos 0
  · have hanti := fexFun_div_strictAntiOn_Ioi ht_pos (by norm_num : (0 : ℝ) < 2) ht2
    dsimp only at hanti
    rw [fexFun_two] at hanti
    have h1 : 1 < fexFun t / t := by norm_num at hanti; exact hanti
    exact (one_lt_div ht_pos).mp h1

private lemma fexFun_scalable {t c : ℝ} (ht : 0 ≤ t) (hc : 1 < c) :
    fexFun (c * t) < c * fexFun t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [mul_zero]
    exact lt_mul_of_one_lt_left (fexFun_pos 0) hc
  · have hct_gt : t < c * t := lt_mul_of_one_lt_left ht_pos hc
    have hanti := fexFun_div_strictAntiOn_Ioi ht_pos (ht_pos.trans hct_gt) hct_gt
    have hmul := mul_lt_mul_of_pos_right hanti (ht_pos.trans hct_gt)
    rw [div_mul_cancel₀ _ (ht_pos.trans hct_gt).ne'] at hmul
    have heq : fexFun t / t * (c * t) = c * fexFun t := by
      field_simp [ht_pos.ne']
    rwa [heq] at hmul

private lemma fexMap_isStandardInterference : Optimization.IsStandardInterference fexMap := by
  refine ⟨fun q _ _ ↦ fexFun_pos (q 0), ?_, ?_⟩
  · intro q₁ q₂ _ hle i
    exact fexFun_strictMono.monotone (hle 0)
  · intro q c hq hc i
    simpa [fexMap_apply, Pi.smul_apply, smul_eq_mul] using fexFun_scalable (hq 0) hc

/-- Properties of `fexMap` (`Ex renato_ex`, `p19.tex:577–604`): `fexMap` is a continuous standard
interference mapping with unique nonnegative fixed point `fun _ ↦ 2`, and for every starting
point `x₁` with `2 < x₁ 0`, iterates remain strictly above `2`, converge to `fun _ ↦ 2`, have
error ratio tending to `1`, and converge neither geometrically nor linearly under any definite
vector norm. -/
theorem fexMap_properties :
    Optimization.IsStandardInterference fexMap ∧
      ContinuousOn fexMap (OrthantMonotone.nonnegOrthant (Fin 1)) ∧
      (∀ x ∈ OrthantMonotone.nonnegOrthant (Fin 1), fexMap x = x ↔ x = fun _ ↦ 2) ∧
      (∀ x₁ : Fin 1 → ℝ, 2 < x₁ 0 →
        (∀ n : ℕ, 2 < fexMap^[n] x₁ 0) ∧
        Tendsto (fun n ↦ fexMap^[n] x₁) atTop (𝓝 (fun _ ↦ 2)) ∧
        Tendsto (fun n ↦ |fexMap^[n + 1] x₁ 0 - 2| / |fexMap^[n] x₁ 0 - 2|) atTop (𝓝 1) ∧
        (∀ (norm : Seminorm ℝ (Fin 1 → ℝ)), IsVectorNorm norm →
          ∀ c ∈ Set.Ico (0 : ℝ) 1,
            ¬ ConvergesGeometrically norm (fun n ↦ fexMap^[n] x₁) (fun _ ↦ 2) c ∧
            ¬ ConvergesLinearly norm (fun n ↦ fexMap^[n] x₁) (fun _ ↦ 2) c)) := by
  have hsi : Optimization.IsStandardInterference fexMap := fexMap_isStandardInterference
  have hcont : ContinuousOn fexMap (OrthantMonotone.nonnegOrthant (Fin 1)) := by
    have hfex_cont : Continuous fexFun := by
      rw [fexFun_def]
      exact continuous_const.div
        (continuous_const.add (Real.continuous_exp.comp (continuous_const.sub continuous_id)))
        (fun t ↦ by positivity)
    exact (continuous_pi fun _ ↦ hfex_cont.comp (continuous_apply 0)).continuousOn
  have hfix_iff :
      ∀ x ∈ OrthantMonotone.nonnegOrthant (Fin 1), fexMap x = x ↔ x = fun _ ↦ 2 := by
    intro x hx
    constructor
    · intro hfx
      have h0 : fexFun (x 0) = x 0 := congrFun hfx 0
      have hx2 : x 0 = 2 := by
        rcases lt_trichotomy (x 0) 2 with hlt | heq | hgt
        · exact absurd h0 (lt_fexFun_of_lt_two (hx 0) hlt).ne'
        · exact heq
        · exact absurd h0 (fexFun_lt_of_two_lt hgt).ne
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hx2
    · rintro rfl
      ext i
      rw [fexMap_apply, fexFun_two]
  refine ⟨hsi, hcont, hfix_iff, fun x₁ hx₁ ↦ ?_⟩
  have hgt2 : ∀ n : ℕ, 2 < fexMap^[n] x₁ 0 := by
    intro n
    induction n with
    | zero => exact hx₁
    | succ n ih =>
      rw [Function.iterate_succ_apply', fexMap_apply, ← fexFun_two]
      exact fexFun_strictMono ih
  have hxStar_nn : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ OrthantMonotone.nonnegOrthant (Fin 1) :=
    fun _ ↦ by norm_num
  have hxStar_fix : fexMap (fun _ : Fin 1 ↦ (2 : ℝ)) = fun _ ↦ 2 :=
    (hfix_iff _ hxStar_nn).mpr rfl
  have hx₁_nn : x₁ ∈ OrthantMonotone.nonnegOrthant (Fin 1) := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    linarith
  have htend_norm : Tendsto (fun n ↦ piNormSeminorm (Fin 1) (fexMap^[n] x₁ - fun _ ↦ 2))
      atTop (𝓝 0) :=
    iterate_tendsto_seminorm_of_isFixedPt hsi hxStar_nn hxStar_fix hx₁_nn (piNormSeminorm (Fin 1))
  have htend : Tendsto (fun n ↦ fexMap^[n] x₁) atTop (𝓝 (fun _ ↦ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [piNormSeminorm_apply] using htend_norm
  have htend0 : Tendsto (fun n ↦ fexMap^[n] x₁ 0) atTop (𝓝 2) :=
    (continuous_apply 0).continuousAt.tendsto.comp htend
  have hratio : Tendsto (fun n ↦ |fexMap^[n + 1] x₁ 0 - 2| / |fexMap^[n] x₁ 0 - 2|)
      atTop (𝓝 1) := by
    have hslope : Tendsto (slope fexFun 2) (𝓝[≠] 2) (𝓝 1) := by
      have hd := hasDerivAt_fexFun 2
      rw [fexDeriv_two] at hd
      exact hasDerivAt_iff_tendsto_slope.mp hd
    have htend_ne : Tendsto (fun n ↦ fexMap^[n] x₁ 0) atTop (𝓝[≠] 2) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0
        (Eventually.of_forall fun n ↦ ne_of_gt (hgt2 n))
    have htend_slope : Tendsto (fun n ↦ slope fexFun 2 (fexMap^[n] x₁ 0)) atTop (𝓝 1) :=
      hslope.comp htend_ne
    refine htend_slope.congr' (Eventually.of_forall fun n ↦ ?_)
    have hn0 : 0 < fexMap^[n] x₁ 0 - 2 := sub_pos.mpr (hgt2 n)
    have hn1 : 0 < fexMap^[n + 1] x₁ 0 - 2 := sub_pos.mpr (hgt2 (n + 1))
    dsimp only
    rw [abs_of_pos hn1, abs_of_pos hn0, Function.iterate_succ_apply', fexMap_apply,
      slope_def_field, fexFun_two]
  refine ⟨hgt2, htend, hratio, fun norm hn c hc ↦ ?_⟩
  have hnot_geom : ¬ ConvergesGeometrically norm (fun n ↦ fexMap^[n] x₁) (fun _ ↦ 2) c := by
    intro hgeom
    obtain ⟨_, γ, hγ_pos, hγ⟩ := convergesGeometrically_iff.mp hgeom
    let e₀ : Fin 1 → ℝ := fun _ ↦ 1
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
    have he₀_pos : 0 < norm e₀ := hn.pos_of_ne_zero he₀_ne
    have hnorm_eq : ∀ n : ℕ,
        norm (fexMap^[n] x₁ - fun _ ↦ 2) = |fexMap^[n] x₁ 0 - 2| * norm e₀ := by
      intro n
      have heq : fexMap^[n] x₁ - (fun _ ↦ 2) = (fexMap^[n] x₁ 0 - 2) • e₀ := by
        ext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp [e₀]
      rw [heq, map_smul_eq_mul, Real.norm_eq_abs]
    rcases hc.1.eq_or_lt with rfl | hc_pos
    · have h1 := hγ 1 le_rfl
      rw [hnorm_eq 1, pow_one, mul_zero] at h1
      have hpos : 0 < |fexMap^[1] x₁ 0 - 2| * norm e₀ :=
        mul_pos (abs_pos.mpr (sub_ne_zero.mpr (hgt2 1).ne')) he₀_pos
      linarith
    · let r : ℝ := (c + 1) / 2
      have hcr : c < r := by dsimp [r]; linarith [hc.2]
      have hr1 : r < 1 := by dsimp [r]; linarith [hc.2]
      have hr_pos : 0 < r := hc_pos.trans hcr
      obtain ⟨N₀, hN₀⟩ := (hratio.eventually (le_mem_nhds hr1)).exists_forall_of_atTop
      let N : ℕ := max N₀ 1
      have hN1 : 1 ≤ N := le_max_right N₀ 1
      have hstep_ge : ∀ k : ℕ,
          r ^ k * |fexMap^[N] x₁ 0 - 2| ≤ |fexMap^[N + k] x₁ 0 - 2| := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hNk : N₀ ≤ N + k := le_trans (le_max_left N₀ 1) (Nat.le_add_right N k)
          have hr_le := hN₀ (N + k) hNk
          have hden_pos : 0 < |fexMap^[N + k] x₁ 0 - 2| :=
            abs_pos.mpr (sub_ne_zero.mpr (hgt2 (N + k)).ne')
          have hmul : r * |fexMap^[N + k] x₁ 0 - 2| ≤ |fexMap^[N + k + 1] x₁ 0 - 2| :=
            (le_div_iff₀ hden_pos).mp hr_le
          rw [pow_succ', mul_assoc, ← add_assoc]
          exact (mul_le_mul_of_nonneg_left ih hr_pos.le).trans hmul
      have hconst_pos : 0 < |fexMap^[N] x₁ 0 - 2| * norm e₀ :=
        mul_pos (abs_pos.mpr (sub_ne_zero.mpr (hgt2 N).ne')) he₀_pos
      have hbound_k : ∀ k : ℕ,
          |fexMap^[N] x₁ 0 - 2| * norm e₀ ≤ (γ * c ^ N) * (c / r) ^ k := by
        intro k
        have h1 : r ^ k * (|fexMap^[N] x₁ 0 - 2| * norm e₀) ≤
            |fexMap^[N + k] x₁ 0 - 2| * norm e₀ := by
          have := mul_le_mul_of_nonneg_right (hstep_ge k) he₀_pos.le
          linarith
        have h2 : |fexMap^[N + k] x₁ 0 - 2| * norm e₀ ≤ γ * c ^ (N + k) := by
          rw [← hnorm_eq (N + k)]
          exact hγ (N + k) (le_trans hN1 (Nat.le_add_right N k))
        have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
        have h3 : r ^ k * (|fexMap^[N] x₁ 0 - 2| * norm e₀) ≤ (γ * c ^ N) * c ^ k := by
          calc
            r ^ k * (|fexMap^[N] x₁ 0 - 2| * norm e₀) ≤ γ * c ^ (N + k) := h1.trans h2
            _ = (γ * c ^ N) * c ^ k := by rw [pow_add]; ring
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ hrk_pos]
        linarith [h3]
      have hcr_nn : 0 ≤ c / r := div_nonneg hc_pos.le hr_pos.le
      have hcr_lt : c / r < 1 := (div_lt_one hr_pos).mpr hcr
      have htend_rhs : Tendsto (fun k : ℕ ↦ (γ * c ^ N) * (c / r) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hcr_nn hcr_lt).const_mul (γ * c ^ N)
      have hle_zero : |fexMap^[N] x₁ 0 - 2| * norm e₀ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hbound_k)
      linarith
  exact ⟨hnot_geom, fun hlin ↦ hnot_geom hlin.convergesGeometrically⟩

/-- Twice differentiability, nonpositive second derivative, concavity on `[0, ∞)`, and global
continuity of `gexFun` (`Ex renato_ex`, `p19.tex:587–603`). -/
theorem gexFun_hasDerivAt_and_concaveOn :
    (∀ t : ℝ, HasDerivAt gexFun (gexDeriv t) t ∧ HasDerivAt gexDeriv (gexDeriv2 t) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), gexDeriv2 t ≤ 0) ∧
      ConcaveOn ℝ (Set.Ici (0 : ℝ)) gexFun ∧
      Continuous gexFun := by
  have hg_deriv : ∀ t : ℝ, HasDerivAt gexFun (gexDeriv t) t := by
    intro t
    rcases lt_trichotomy t 2 with hlt | rfl | hgt
    · have hev : gexFun =ᶠ[𝓝 t] id := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [gexFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hs).le h]; rfl
      have hd : gexDeriv t = 1 := by
        rw [gexDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      rw [hd]
      exact (hasDerivAt_id t).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt gexFun 1 (Set.Iic 2) 2 := by
        refine (hasDerivAt_id (2 : ℝ)).hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) le_rfl
        rw [gexFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h]; rfl
      have hright : HasDerivWithinAt gexFun (fexDeriv 2) (Set.Ici 2) 2 := by
        refine (hasDerivAt_fexFun 2).hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) le_rfl
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_gt
        · rw [gexFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), fexFun_two]
        · rw [gexFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd hs_gt (not_lt.mpr h)]
      rw [fexDeriv_two] at hright
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hd2 : gexDeriv 2 = 1 := by rw [gexDeriv_apply]; simp
      rwa [hd2]
    · have hev : gexFun =ᶠ[𝓝 t] fexFun := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [gexFun_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hs) (not_lt.mpr h)]
      have hd : gexDeriv t = fexDeriv t := by
        rw [gexDeriv_apply, fexDeriv, ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]
      rw [hd]
      exact (hasDerivAt_fexFun t).congr_of_eventuallyEq hev
  have hg_deriv2 : ∀ t : ℝ, HasDerivAt gexDeriv (gexDeriv2 t) t := by
    intro t
    rcases lt_trichotomy t 2 with hlt | rfl | hgt
    · have hev : gexDeriv =ᶠ[𝓝 t] (fun _ ↦ 1) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [gexDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hs).le h]
      have hd : gexDeriv2 t = 0 := by
        rw [gexDeriv2_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      rw [hd]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt gexDeriv 0 (Set.Iic 2) 2 := by
        refine (hasDerivAt_const (2 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_mem
          (fun s hs ↦ ?_) le_rfl
        rw [gexDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h]
      have hright : HasDerivWithinAt gexDeriv (fexDeriv2 2) (Set.Ici 2) 2 := by
        refine (hasDerivAt_fexDeriv 2).hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) le_rfl
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_gt
        · rw [gexDeriv_apply, fexDeriv_two, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        · rw [gexDeriv_apply, fexDeriv,
            ite_eq_right_iff.mpr fun h ↦ absurd hs_gt (not_lt.mpr h)]
      rw [fexDeriv2_two] at hright
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hd2 : gexDeriv2 2 = 0 := by rw [gexDeriv2_apply]; simp
      rwa [hd2]
    · have hev : gexDeriv =ᶠ[𝓝 t] fexDeriv := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [gexDeriv_apply, fexDeriv,
          ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hs) (not_lt.mpr h)]
      have hd : gexDeriv2 t = fexDeriv2 t := by
        rw [gexDeriv2_apply, fexDeriv2, ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]
      rw [hd]
      exact (hasDerivAt_fexDeriv t).congr_of_eventuallyEq hev
  have hg2_nonpos : ∀ t ∈ Set.Ici (0 : ℝ), gexDeriv2 t ≤ 0 := fun t _ ↦ by
    rw [gexDeriv2_apply]
    split_ifs with ht
    · exact le_rfl
    · have hgt : 2 < t := not_le.mp ht
      have hsub : Real.exp 2 - Real.exp t ≤ 0 := sub_nonpos.mpr (Real.exp_le_exp.mpr hgt.le)
      have hnum : 4 * Real.exp (2 + t) * (Real.exp 2 - Real.exp t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hg_cont : Continuous gexFun :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
  have hderiv_eq : deriv gexFun = gexDeriv := funext fun t ↦ (hg_deriv t).deriv
  have hderiv2_eq : ∀ t : ℝ, deriv^[2] gexFun t = gexDeriv2 t := fun t ↦ by
    change deriv (deriv gexFun) t = gexDeriv2 t
    rw [hderiv_eq]
    exact (hg_deriv2 t).deriv
  have hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) gexFun := by
    refine concaveOn_of_deriv2_nonpos (convex_Ici (0 : ℝ)) hg_cont.continuousOn ?_ ?_ ?_
    · exact fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
    · rw [hderiv_eq]
      exact fun t _ ↦ (hg_deriv2 t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [hderiv2_eq t]
      exact hg2_nonpos t (interior_subset ht)
  exact ⟨fun t ↦ ⟨hg_deriv t, hg_deriv2 t⟩, hg2_nonpos, hg_conc, hg_cont⟩

/-- Properties of `gexMap` (`Ex renato_ex`, `p19.tex:577–604`): `gexMap` is continuous and
concave on `nonnegOrthant (Fin 1)`, fixes `0` (hence is not positive concave), has fixed-point
set `{x | x 0 ∈ [0, 2]}`, and agrees on iterates starting at `x₁ 0 > 2` with `fexMap`, thus
failing geometric and linear convergence in every definite vector norm. -/
theorem gexMap_properties :
    (∀ i : Fin 1, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant (Fin 1)) (fun x ↦ gexMap x i)) ∧
      ContinuousOn gexMap (OrthantMonotone.nonnegOrthant (Fin 1)) ∧
      gexMap 0 = 0 ∧
      ¬ Optimization.IsPositiveConcave gexMap ∧
      {x ∈ OrthantMonotone.nonnegOrthant (Fin 1) | gexMap x = x} =
        {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 2} ∧
      (∀ x₁ : Fin 1 → ℝ, 2 < x₁ 0 →
        (∀ n : ℕ, gexMap^[n] x₁ = fexMap^[n] x₁) ∧
        Tendsto (fun n ↦ gexMap^[n] x₁) atTop (𝓝 (fun _ ↦ 2)) ∧
        Tendsto (fun n ↦ |gexMap^[n + 1] x₁ 0 - 2| / |gexMap^[n] x₁ 0 - 2|) atTop (𝓝 1) ∧
        (∀ (norm : Seminorm ℝ (Fin 1 → ℝ)), IsVectorNorm norm →
          ∀ c ∈ Set.Ico (0 : ℝ) 1,
            ¬ ConvergesGeometrically norm (fun n ↦ gexMap^[n] x₁) (fun _ ↦ 2) c ∧
            ¬ ConvergesLinearly norm (fun n ↦ gexMap^[n] x₁) (fun _ ↦ 2) c)) := by
  obtain ⟨_, _, hg_conc, hg_cont⟩ := gexFun_hasDerivAt_and_concaveOn
  have hconvex : Convex ℝ (OrthantMonotone.nonnegOrthant (Fin 1)) := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hgMap_conc :
      ∀ i : Fin 1, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant (Fin 1)) (fun x ↦ gexMap x i) := by
    intro i
    refine ⟨hconvex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa [gexMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hg_conc.2 (hx 0) (hy 0) ha hb hab
  have hgMap_cont : ContinuousOn gexMap (OrthantMonotone.nonnegOrthant (Fin 1)) :=
    (continuous_pi fun _ ↦ hg_cont.comp (continuous_apply 0)).continuousOn
  have hg0 : gexMap 0 = 0 := by
    ext i
    simp only [gexMap_apply, Pi.zero_apply, gexFun_apply]
    norm_num
  have hnot_pc : ¬ Optimization.IsPositiveConcave gexMap := by
    intro hpc
    have hpos := hpc.pos 0 (OrthantMonotone.zero_mem_nonnegOrthant (Fin 1)) 0
    rw [hg0] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hfix_set :
      {x ∈ OrthantMonotone.nonnegOrthant (Fin 1) | gexMap x = x} =
        {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 2} := by
    ext x
    constructor
    · rintro ⟨hx_nn, hfx⟩
      refine ⟨hx_nn 0, ?_⟩
      by_contra hgt
      have hx2 : 2 < x 0 := not_le.mp hgt
      have h0 : gexFun (x 0) = x 0 := congrFun hfx 0
      rw [gexFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at h0
      exact (fexFun_lt_of_two_lt hx2).ne h0
    · rintro ⟨hx0, hx2⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        exact hx0
      · ext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [gexMap_apply, gexFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
  obtain ⟨_, _, _, hfex_props⟩ := fexMap_properties
  refine ⟨hgMap_conc, hgMap_cont, hg0, hnot_pc, hfix_set, fun x₁ hx₁ ↦ ?_⟩
  obtain ⟨hf_gt2, hf_tend, hf_ratio, hf_not⟩ := hfex_props x₁ hx₁
  have hiter_eq : ∀ n : ℕ, gexMap^[n] x₁ = fexMap^[n] x₁ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext i
      have hnot_le : ¬ fexMap^[n] x₁ 0 ≤ 2 := not_le.mpr (hf_gt2 n)
      rw [gexMap_apply, gexFun_apply, fexMap_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]
  have hg_tend : Tendsto (fun n ↦ gexMap^[n] x₁) atTop (𝓝 (fun _ ↦ 2)) := by
    simpa only [hiter_eq] using hf_tend
  have hg_ratio :
      Tendsto (fun n ↦ |gexMap^[n + 1] x₁ 0 - 2| / |gexMap^[n] x₁ 0 - 2|) atTop (𝓝 1) := by
    simpa only [hiter_eq] using hf_ratio
  refine ⟨hiter_eq, hg_tend, hg_ratio, fun norm hn c hc ↦ ?_⟩
  simpa only [hiter_eq] using hf_not norm hn c hc

/-- Perturbed positive concave mapping `gexPerturbed ε` (`Ex example.linear`, `Rem 611–613`):
for every `ε > 0`, `gexPerturbed ε` is continuous and positive concave, admits a unique
nonnegative fixed point `xStar` satisfying `2 < xStar 0`, and converges geometrically to `xStar`
from any nonnegative starting point in any definite vector norm. -/
theorem gexPerturbed_properties {ε : ℝ} (hε : 0 < ε) :
    Optimization.IsPositiveConcave (gexPerturbed ε) ∧
      ContinuousOn (gexPerturbed ε) (OrthantMonotone.nonnegOrthant (Fin 1)) ∧
      (∃! xStar ∈ OrthantMonotone.nonnegOrthant (Fin 1), gexPerturbed ε xStar = xStar) ∧
      ∀ xStar ∈ OrthantMonotone.nonnegOrthant (Fin 1), gexPerturbed ε xStar = xStar →
        2 < xStar 0 ∧
        ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x₁ ∈ OrthantMonotone.nonnegOrthant (Fin 1),
            ∀ (norm : Seminorm ℝ (Fin 1 → ℝ)), IsVectorNorm norm →
              ConvergesGeometrically norm (fun n ↦ (gexPerturbed ε)^[n] x₁) xStar c := by
  obtain ⟨hg_conc, hg_cont, _, _, _, _⟩ := gexMap_properties
  have hpc : Optimization.IsPositiveConcave (gexPerturbed ε) := by
    refine ⟨fun x hx i ↦ ?_, fun i ↦ ?_⟩
    · simp only [gexPerturbed_apply, gexFun_apply]
      split_ifs
      · linarith [hx 0]
      · linarith [fexFun_pos (x 0)]
    · exact (hg_conc i).add_const ε
  have hcont : ContinuousOn (gexPerturbed ε) (OrthantMonotone.nonnegOrthant (Fin 1)) :=
    hg_cont.add continuousOn_const
  have hsi := hpc.isStandardInterference
  let qBar : Fin 1 → ℝ := fun _ ↦ 4 + ε
  have hqBar_nn : qBar ∈ OrthantMonotone.nonnegOrthant (Fin 1) := fun _ ↦ by linarith
  have hqBar_sub : gexPerturbed ε qBar ≤ qBar := fun i ↦ by
    simp only [gexPerturbed_apply, qBar, gexFun_apply]
    split_ifs with hle
    · linarith
    · have hf_lt : fexFun (4 + ε) < 4 := by
        rw [fexFun_apply]
        have hden : 1 < 1 + Real.exp (2 - (4 + ε)) := by linarith [Real.exp_pos (2 - (4 + ε))]
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      linarith
  obtain ⟨xStar, hxStar_pos, hxStar_fix, _⟩ :=
    hsi.exists_fixedPoint_le_of_subinvariant ⟨qBar, hqBar_nn, hqBar_sub⟩
  have hxStar_nn : xStar ∈ OrthantMonotone.nonnegOrthant (Fin 1) := fun i ↦ (hxStar_pos i).le
  have hex_uniq : ∃! y ∈ OrthantMonotone.nonnegOrthant (Fin 1), gexPerturbed ε y = y :=
    ⟨xStar, ⟨hxStar_nn, hxStar_fix⟩,
      fun y ⟨hy_nn, hy_fix⟩ ↦ fixedPoint_unique hsi hy_nn hxStar_nn hy_fix hxStar_fix⟩
  refine ⟨hpc, hcont, hex_uniq, fun y hy_nn hy_fix ↦ ?_⟩
  have hgt2 : 2 < y 0 := by
    by_contra hle
    have h0 := congrFun hy_fix 0
    simp only [gexPerturbed_apply, gexFun_apply] at h0
    split_ifs at h0 with h
    · linarith
    · exact absurd (not_lt.mp hle) h
  exact ⟨hgt2, isPositiveConcave_convergesGeometrically hpc hcont hy_nn hy_fix⟩

/-- Concrete specialization of `gexPerturbed_properties` for `ε = 1 / 1000`
(`Ex example.linear`, `p19.tex:606–610`). -/
theorem exampleLinear_oneThousandth :
    Optimization.IsPositiveConcave (gexPerturbed (1 / 1000)) ∧
      ContinuousOn (gexPerturbed (1 / 1000)) (OrthantMonotone.nonnegOrthant (Fin 1)) ∧
      (∃! xStar ∈ OrthantMonotone.nonnegOrthant (Fin 1),
        gexPerturbed (1 / 1000) xStar = xStar) ∧
      ∀ xStar ∈ OrthantMonotone.nonnegOrthant (Fin 1),
        gexPerturbed (1 / 1000) xStar = xStar →
        2 < xStar 0 ∧
        ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x₁ ∈ OrthantMonotone.nonnegOrthant (Fin 1),
            ∀ (norm : Seminorm ℝ (Fin 1 → ℝ)), IsVectorNorm norm →
              ConvergesGeometrically norm (fun n ↦ (gexPerturbed (1 / 1000))^[n] x₁) xStar c :=
  gexPerturbed_properties (by norm_num : (0 : ℝ) < 1 / 1000)

end Counterexample

/-! ### 4. Spectral Radius Lower Bound (`Prop prop.linearc`, `Rem 648–657`) -/

section SpectralRadiusLowerBound

/-- **Cavalcante (2018), Proposition 5(iii) (`eq.lowerbound`, `p19.tex:637–641`)**: if `v ≥ 0`
is an asymptotic eigenvector `asymptoticMap f v = ρ • v` (`ρ ≥ 0`) of a positive concave
mapping `f` with fixed point `xStar` and `xStar + ε • v ≤ x₁` or `x₁ + ε • v ≤ xStar` (`ε ≥ 0`),
then the order separation propagates with rate `ρ ^ n` and yields the norm lower bounds in both
arbitrary definite vector norms and `piNormSeminorm ι`. -/
theorem iterate_sub_fixedPoint_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    {xStar : ι → ℝ} (hxStar : xStar ∈ OrthantMonotone.nonnegOrthant ι) (hfix : f xStar = xStar)
    {v : ι → ℝ} (hv : v ∈ OrthantMonotone.nonnegOrthant ι)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hfeig : asymptoticMap f v = ρ • v)
    {ε : ℝ} (hε : 0 ≤ ε) {x₁ : ι → ℝ} (hx₁ : x₁ ∈ OrthantMonotone.nonnegOrthant ι)
    (hord : xStar + ε • v ≤ x₁ ∨ x₁ + ε • v ≤ xStar) :
    (∀ n : ℕ, xStar + (ρ ^ n * ε) • v ≤ f^[n] x₁ ∨ f^[n] x₁ + (ρ ^ n * ε) • v ≤ xStar) ∧
      (∀ (norm : Seminorm ℝ (ι → ℝ)), IsVectorNorm norm →
        ∀ n : ℕ, ρ ^ n * ε * norm v ≤ normalityConstant norm * norm (f^[n] x₁ - xStar)) ∧
      (∀ n : ℕ, ρ ^ n * ε * piNormSeminorm ι v ≤ piNormSeminorm ι (f^[n] x₁ - xStar)) := by
  have hsi := hf.isStandardInterference
  have hside :
      (xStar + ε • v ≤ x₁ → ∀ n : ℕ, xStar + (ρ ^ n * ε) • v ≤ f^[n] x₁) ∧
      (x₁ + ε • v ≤ xStar → ∀ n : ℕ, f^[n] x₁ + (ρ ^ n * ε) • v ≤ xStar) := by
    constructor
    · intro hinit n
      induction n with
      | zero => simpa using hinit
      | succ n ih =>
        have hcoef : 0 ≤ ρ ^ n * ε := mul_nonneg (pow_nonneg hρ n) hε
        let w : ι → ℝ := (ρ ^ n * ε) • v
        have hw_nn : w ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ mul_nonneg hcoef (hv i)
        have hxw_nn : xStar + w ∈ OrthantMonotone.nonnegOrthant ι :=
          fun i ↦ add_nonneg (hxStar i) (hw_nn i)
        have hmono : f (xStar + w) ≤ f (f^[n] x₁) :=
          hsi.mono (f^[n] x₁) (xStar + w) hxw_nn ih
        have hsup : f xStar + asymptoticMap f w ≤ f (xStar + w) :=
          le_add_asymptoticMap_of_concave hf hxStar hw_nn
        have hasym : asymptoticMap f w = (ρ ^ (n + 1) * ε) • v := by
          dsimp [w]
          rw [asymptoticMap_smul hsi hv hcoef, hfeig, smul_smul, pow_succ']
          ring_nf
        rw [hfix, hasym] at hsup
        rw [Function.iterate_succ_apply']
        exact hsup.trans hmono
    · intro hinit n
      induction n with
      | zero => simpa using hinit
      | succ n ih =>
        have hcoef : 0 ≤ ρ ^ n * ε := mul_nonneg (pow_nonneg hρ n) hε
        let w : ι → ℝ := (ρ ^ n * ε) • v
        have hw_nn : w ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ mul_nonneg hcoef (hv i)
        have hfn_nn : f^[n] x₁ ∈ OrthantMonotone.nonnegOrthant ι := hsi.iterate_nonneg hx₁ n
        have hfw_nn : f^[n] x₁ + w ∈ OrthantMonotone.nonnegOrthant ι :=
          fun i ↦ add_nonneg (hfn_nn i) (hw_nn i)
        have hmono : f (f^[n] x₁ + w) ≤ f xStar := hsi.mono xStar (f^[n] x₁ + w) hfw_nn ih
        have hsup : f (f^[n] x₁) + asymptoticMap f w ≤ f (f^[n] x₁ + w) :=
          le_add_asymptoticMap_of_concave hf hfn_nn hw_nn
        have hasym : asymptoticMap f w = (ρ ^ (n + 1) * ε) • v := by
          dsimp [w]
          rw [asymptoticMap_smul hsi hv hcoef, hfeig, smul_smul, pow_succ']
          ring_nf
        rw [hfix] at hmono
        rw [hasym, ← Function.iterate_succ_apply' f n x₁] at hsup
        exact hsup.trans hmono
  have hord_n : ∀ n : ℕ,
      xStar + (ρ ^ n * ε) • v ≤ f^[n] x₁ ∨ f^[n] x₁ + (ρ ^ n * ε) • v ≤ xStar := fun n ↦
    hord.elim (fun h ↦ Or.inl (hside.1 h n)) (fun h ↦ Or.inr (hside.2 h n))
  refine ⟨hord_n, fun norm hn n ↦ ?_, fun n ↦ ?_⟩
  · have hcoef : 0 ≤ ρ ^ n * ε := mul_nonneg (pow_nonneg hρ n) hε
    let w : ι → ℝ := (ρ ^ n * ε) • v
    have hw_nn : w ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ mul_nonneg hcoef (hv i)
    have hnorm_w : norm w = ρ ^ n * ε * norm v := by
      dsimp [w]
      rw [map_smul_eq_mul, Real.norm_of_nonneg hcoef]
    rw [← hnorm_w]
    rcases hord_n n with hle | hle
    · have hdiff_nn : f^[n] x₁ - xStar ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ by
        simp only [Pi.sub_apply, sub_nonneg]
        have hi := hle i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        linarith [mul_nonneg hcoef (hv i)]
      have hw_le : w ≤ f^[n] x₁ - xStar := fun i ↦ by
        have hi := hle i
        simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      exact le_normalityConstant_mul hn hw_nn hdiff_nn hw_le
    · have hdiff_nn : xStar - f^[n] x₁ ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ by
        simp only [Pi.sub_apply, sub_nonneg]
        have hi := hle i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        linarith [mul_nonneg hcoef (hv i)]
      have hw_le : w ≤ xStar - f^[n] x₁ := fun i ↦ by
        have hi := hle i
        simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      have hnc := le_normalityConstant_mul hn hw_nn hdiff_nn hw_le
      rwa [← neg_sub (f^[n] x₁) xStar, map_neg_eq_map] at hnc
  · have hcoef : 0 ≤ ρ ^ n * ε := mul_nonneg (pow_nonneg hρ n) hε
    let w : ι → ℝ := (ρ ^ n * ε) • v
    have hw_nn : w ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ mul_nonneg hcoef (hv i)
    have hnorm_w : piNormSeminorm ι w = ρ ^ n * ε * piNormSeminorm ι v := by
      dsimp [w]
      rw [map_smul_eq_mul, Real.norm_of_nonneg hcoef]
    rw [← hnorm_w, piNormSeminorm_apply, piNormSeminorm_apply]
    rcases hord_n n with hle | hle
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (hw_nn i)]
      have hi := hle i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hsub : w i ≤ (f^[n] x₁ - xStar) i := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact hsub.trans (le_trans (le_abs_self _) (norm_le_pi_norm (f^[n] x₁ - xStar) i))
    · rw [← norm_neg (f^[n] x₁ - xStar), neg_sub]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (hw_nn i)]
      have hi := hle i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hsub : w i ≤ (xStar - f^[n] x₁) i := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact hsub.trans (le_trans (le_abs_self _) (norm_le_pi_norm (xStar - f^[n] x₁) i))

/-- **Proposition `prop.linearc` (`p19.tex:630–642`)**: any local Thompson contraction factor
`c ∈ [0, 1)` of a continuous positive concave mapping `f` on a neighborhood `U ⊆ PosOrthant ι` of
its fixed point `xStar` satisfies `nonlinearSpectralRadius f ≤ c`. -/
theorem nonlinearSpectralRadius_le_localContractionFactor {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    {xStar : ι → ℝ} (hxStar : xStar ∈ OrthantMonotone.nonnegOrthant ι) (hfix : f xStar = xStar)
    {U : Set (ι → ℝ)} (hU_sub : U ⊆ Metric.PosOrthant ι) (hU_nhds : U ∈ 𝓝 xStar)
    {c : ℝ} (hcontr : IsLocalThompsonContraction f U c) :
    nonlinearSpectralRadius f ≤ c := by
  have := Fintype.ofFinite ι
  have hc_mem := (isLocalThompsonContraction_iff.mp hcontr).1
  set ρ : ℝ := nonlinearSpectralRadius f
  have hρ_nn : 0 ≤ ρ := nonlinearSpectralRadius_nonneg f
  rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
  · rw [← hρ0]
    exact hc_mem.1
  · have hsi := hf.isStandardInterference
    obtain ⟨hmem, _⟩ := exists_eigenpair_nonlinearSpectralRadius hsi hf_cont
    obtain ⟨_, v, hv_nn, hv_ne, hfeig⟩ := (mem_asymptoticEigenvalues_iff f _).mp hmem
    have hv_nn' : v ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ hv_nn i
    have hv_norm_pos : 0 < piNormSeminorm ι v :=
      (isVectorNorm_piNormSeminorm ι).pos_of_ne_zero hv_ne
    let ε : ℝ := 1
    let x₁ : ι → ℝ := xStar + ε • v
    have hx₁_nn : x₁ ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦
      add_nonneg (hxStar i) (mul_nonneg zero_le_one (hv_nn i))
    have hord : xStar + ε • v ≤ x₁ ∨ x₁ + ε • v ≤ xStar := Or.inl le_rfl
    have hlb := (iterate_sub_fixedPoint_lower_bound hf hxStar hfix hv_nn' hρ_nn hfeig
      zero_le_one hx₁_nn hord).2.2
    have heps_v_pos : 0 < ε * piNormSeminorm ι v := by simpa [ε] using hv_norm_pos
    have hcontra_rate : ∀ {u : ℝ}, 0 ≤ u → u < ρ →
        ¬ ConvergesGeometrically (piNormSeminorm ι) (fun n ↦ f^[n] x₁) xStar u := by
      intro u hu_nn hu_lt hgeom
      obtain ⟨_, γ, hγ_pos, hγ⟩ := convergesGeometrically_iff.mp hgeom
      have hbound_n : ∀ n : ℕ, 1 ≤ n →
          ε * piNormSeminorm ι v ≤ γ * (u / ρ) ^ n := fun n hn1 ↦ by
        have hlow := hlb n
        have hup := hγ n hn1
        have hρn_pos : 0 < ρ ^ n := pow_pos hρ_pos n
        have h1 : ρ ^ n * (ε * piNormSeminorm ι v) ≤ γ * u ^ n := by
          calc
            ρ ^ n * (ε * piNormSeminorm ι v)
                = ρ ^ n * ε * piNormSeminorm ι v := by ring
            _ ≤ piNormSeminorm ι (f^[n] x₁ - xStar) := hlow
            _ ≤ γ * u ^ n := hup
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ hρn_pos]
        linarith [h1]
      have hur_nn : 0 ≤ u / ρ := div_nonneg hu_nn hρ_pos.le
      have hur_lt : u / ρ < 1 := (div_lt_one hρ_pos).mpr hu_lt
      have htend_rhs : Tendsto (fun n : ℕ ↦ γ * (u / ρ) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hur_nn hur_lt).const_mul γ
      have hle_zero : ε * piNormSeminorm ι v ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
          (Eventually.of_forall fun n ↦ by
            by_cases hn1 : 1 ≤ n
            · exact hbound_n n hn1
            · have hn0 : n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hn1)
              subst hn0
              have hup1 := hbound_n 1 le_rfl
              have hpow1 : (u / ρ) ^ 1 ≤ (u / ρ) ^ 0 := by
                rw [pow_one, pow_zero]
                exact hur_lt.le
              exact hup1.trans (mul_le_mul_of_nonneg_left hpow1 hγ_pos.le))
      linarith
    have hloc := local_thompsonContraction_convergesGeometrically hsi hf_cont hxStar hfix
      hU_sub hU_nhds hcontr hx₁_nn (piNormSeminorm ι) (isVectorNorm_piNormSeminorm ι)
    rcases hc_mem.1.eq_or_lt with hc0 | hc_pos
    · let u : ℝ := min (ρ / 2) (1 / 2)
      have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min (half_pos hρ_pos) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num)⟩
      have hu_lt : u < ρ := (min_le_left _ _).trans_lt (by linarith)
      exact absurd (hloc.2 hc0.symm u hu_Ioo) (hcontra_rate hu_Ioo.1.le hu_lt)
    · by_contra hlt
      push Not at hlt
      exact absurd (hloc.1 hc_pos) (hcontra_rate hc_pos.le hlt)

/-- **Consistency remark (`p19.tex:648–657`)**: the explicit local contraction factor
`c = contractionRateFun μ (Real.exp d₀)` from `Proposition l3` lies in `[ρ(f_∞), 1)`, serves
simultaneously as a local Thompson contraction factor on `U` (`Prop l3`), a lower-bounded factor
above `ρ(f_∞)` (`Prop prop.linearc`), and a global geometric convergence factor in every definite
vector norm (`Prop p1`), while approaching `1 - μ` as `λ → 1⁺`. -/
theorem localContractionFactor_consistency_remark {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι))
    {xStar : ι → ℝ} (hxStar : xStar ∈ OrthantMonotone.nonnegOrthant ι) (hfix : f xStar = xStar)
    {U : Set (ι → ℝ)} (_hU_comp : IsCompact U) (hU_sub : U ⊆ Metric.PosOrthant ι)
    (hU_nhds : U ∈ 𝓝 xStar) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hU_diam : ∀ x ∈ U, ∀ y ∈ U, Metric.thompsonDist x y ≤ d₀)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hμ_bd : ∀ x ∈ U, μ • f x ≤ f 0) :
    let c := contractionRateFun μ (Real.exp d₀)
    c ∈ Set.Ico (nonlinearSpectralRadius f) 1 ∧
      IsLocalThompsonContraction f U c ∧
      (∀ x₁ ∈ OrthantMonotone.nonnegOrthant ι,
        ∀ (norm : Seminorm ℝ (ι → ℝ)), IsVectorNorm norm →
          ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar c) ∧
      Filter.Tendsto (contractionRateFun μ) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 - μ)) := by
  intro c
  have := Fintype.ofFinite ι
  obtain ⟨hc_Ioo, hcontr⟩ :=
    IsPositiveConcave.isLocalThompsonContraction_explicit hf hU_sub hd₀ hU_diam hμ hμ_bd
  have hrho_le : nonlinearSpectralRadius f ≤ c :=
    nonlinearSpectralRadius_le_localContractionFactor hf hf_cont hxStar hfix hU_sub hU_nhds hcontr
  refine ⟨⟨hrho_le, hc_Ioo.2⟩, hcontr, fun x₁ hx₁ norm hn ↦ ?_, tendsto_contractionRateFun_one hμ⟩
  exact (local_thompsonContraction_convergesGeometrically hf.isStandardInterference hf_cont
    hxStar hfix hU_sub hU_nhds hcontr hx₁ norm hn).1 hc_Ioo.1

end SpectralRadiusLowerBound

end Papers.arxiv_2110_11055
