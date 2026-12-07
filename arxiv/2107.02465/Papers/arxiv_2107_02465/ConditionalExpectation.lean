module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02465.Representation

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Expectation Interval Bounds Under Sublinear Independence

This module proves Proposition 2.1 (Eq. (7)) of Hu, Li, and Li
(`arXiv:2107.02465`): if `X_{j+1}` is independent of `(X_0, …, X_j)` under `(Ω, ℋ, 𝔼̂)` and
`𝔼̂[|X_{j+1}|^{1+α}] < ∞` for some `α > 0`, then for every probability measure `P` in the credal
set `credalSet S X`,
`-𝔼̂[-X_{j+1}] ≤ E_P[X̃_{j+1} | ℱ_{j+1}] ≤ 𝔼̂[X_{j+1}]` `P`-almost surely,
together with the `j = 0` (`ℱ_0 = ⊥`) base case and the unified sequential-independence wrapper
`condExp_coordRV_mem_Icc_of_seq`.

## Main declarations

* `Papers.«arxiv-2107.02465».condExp_coordRV_mem_Icc`: Proposition 2.1 (Eq. (7)) for `X_{j+1}`
  independent of `(X_0, …, X_j)`.
* `Papers.«arxiv-2107.02465».condExp_coordRV_zero_mem_Icc`: base case at coordinate `0`.
* `Papers.«arxiv-2107.02465».condExp_coordRV_mem_Icc_of_seq`: unified conditional expectation
  bounds for all coordinates `i : Fin n` under `IsSeqIndependent`.

## Source correspondence

* Proposition 2.1 (Eq. (7)): `condExp_coordRV_mem_Icc`,
  `condExp_coordRV_zero_mem_Icc`, `condExp_coordRV_mem_Icc_of_seq`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

private lemma isBoundedLipschitz_compactCutoff {m : ℕ} (K : Set (Fin m → ℝ)) (k : ℕ) :
    IsBoundedLipschitz (fun u : Fin m → ℝ ↦ max (0 : ℝ) (1 - (k : ℝ) * Metric.infDist u K)) := by
  refine ⟨⟨1, fun u ↦ abs_le.mpr ⟨
    le_trans (by norm_num) (le_max_left (0 : ℝ) (1 - (k : ℝ) * Metric.infDist u K)),
    max_le zero_le_one (by
      have hk : 0 ≤ (k : ℝ) * Metric.infDist u K :=
        mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg
      linarith)⟩⟩, ⟨(k : ℝ), Nat.cast_nonneg k, fun u v ↦ ?_⟩⟩
  have h1 : |max (0 : ℝ) (1 - (k : ℝ) * Metric.infDist u K) -
      max (0 : ℝ) (1 - (k : ℝ) * Metric.infDist v K)| ≤
      |(1 - (k : ℝ) * Metric.infDist u K) - (1 - (k : ℝ) * Metric.infDist v K)| := by
    simpa only [max_comm (0 : ℝ)] using
      abs_max_sub_max_le_abs (1 - (k : ℝ) * Metric.infDist u K)
        (1 - (k : ℝ) * Metric.infDist v K) 0
  refine h1.trans ?_
  rw [show (1 - (k : ℝ) * Metric.infDist u K) - (1 - (k : ℝ) * Metric.infDist v K) =
    (k : ℝ) * (Metric.infDist v K - Metric.infDist u K) by ring, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg k)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := v) (y := u) (s := K), dist_comm v u],
     by linarith [Metric.infDist_le_infDist_add_dist (x := u) (y := v) (s := K)]⟩

private lemma isBoundedLipschitz_prodMul {m : ℕ}
    {ψ : (Fin m → ℝ) → ℝ} (hψ : IsBoundedLipschitz ψ)
    {f : ℝ → ℝ} (hf : IsBoundedLipschitz f) :
    IsBoundedLipschitz (fun p : (Fin m → ℝ) × ℝ ↦ ψ p.1 * f p.2) := by
  obtain ⟨⟨Bψ, hBψ⟩, ⟨Lψ, hLψ0, hLψ⟩⟩ := hψ
  obtain ⟨⟨Bf, hBf⟩, ⟨Lf, hLf0, hLf⟩⟩ := hf
  have hBψ0 : 0 ≤ Bψ := le_trans (abs_nonneg (ψ 0)) (hBψ 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg (f 0)) (hBf 0)
  refine ⟨⟨Bψ * Bf, fun p ↦ ?_⟩, ⟨Bψ * Lf + Bf * Lψ, by positivity, fun p q ↦ ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul (hBψ p.1) (hBf p.2) (abs_nonneg _) hBψ0
  · have hd1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have hd2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    calc |ψ p.1 * f p.2 - ψ q.1 * f q.2|
        = |ψ p.1 * (f p.2 - f q.2) + (ψ p.1 - ψ q.1) * f q.2| := by ring_nf
      _ ≤ |ψ p.1| * |f p.2 - f q.2| + |ψ p.1 - ψ q.1| * |f q.2| := by
          simpa only [abs_mul] using abs_add_le (ψ p.1 * (f p.2 - f q.2)) ((ψ p.1 - ψ q.1) * f q.2)
      _ ≤ Bψ * (Lf * dist p.2 q.2) + (Lψ * dist p.1 q.1) * Bf :=
          add_le_add
            (mul_le_mul (hBψ p.1) (hLf p.2 q.2) (abs_nonneg _) hBψ0)
            (mul_le_mul (hLψ p.1 q.1) (hBf q.2) (abs_nonneg _)
              (mul_nonneg hLψ0 (dist_nonneg (x := p.1) (y := q.1))))
      _ ≤ Bψ * (Lf * dist p q) + (Lψ * dist p q) * Bf :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hLf0) hBψ0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hLψ0) hBf0)
      _ = (Bψ * Lf + Bf * Lψ) * dist p q := by ring

/-- Elementary `L^r` quasi-triangle inequality: for `1 ≤ r`,
`|a - b|^r ≤ 2^{r - 1} (|a|^r + |b|^r)`. -/
theorem abs_sub_rpow_le_two_rpow_mul (a b r : ℝ) (hr : 1 ≤ r) :
    |a - b| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|a| ^ r + |b| ^ r) := by
  have h1 : |a - b| ^ r ≤ (|a| + |b|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _)
      (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)) (by linarith)
  have hconv := (convexOn_rpow hr).2
    (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b| = (|a| + |b|) / 2 := by ring
  rw [hhalf, Real.div_rpow (by positivity) zero_le_two] at hconv
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two r
  have hmul := mul_le_mul_of_nonneg_left hconv h2r_pos.le
  rw [mul_div_cancel₀ _ h2r_pos.ne'] at hmul
  have hpow : (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |a| ^ r + (1 / 2 : ℝ) * |b| ^ r) =
      (2 : ℝ) ^ (r - 1) * (|a| ^ r + |b| ^ r) := by
    have h2eq : (2 : ℝ) ^ r * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 1) := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
    calc (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |a| ^ r + (1 / 2 : ℝ) * |b| ^ r)
        = ((2 : ℝ) ^ r * (1 / 2 : ℝ)) * (|a| ^ r + |b| ^ r) := by ring
      _ = (2 : ℝ) ^ (r - 1) * (|a| ^ r + |b| ^ r) := by rw [h2eq]
  exact h1.trans (hmul.trans_eq hpow)

private lemma condExp_coordRV_le_of_independent {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {j : ℕ} (hj : j + 1 < n)
    (hind : IsIndependentOf S
      (fun ω (k : Fin (j + 1)) ↦ X ⟨k.1, Nat.lt_trans k.2 hj⟩ ω) (X ⟨j + 1, hj⟩))
    {α : ℝ} (hα : 0 < α)
    (hX_mom : (fun ω ↦ |X ⟨j + 1, hj⟩ ω| ^ (1 + α)) ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X) :
    (P : Measure (Fin n → ℝ))[coordRV n ⟨j + 1, hj⟩ | coordFiltration n (j + 1)] ≤ᵐ[
      (P : Measure (Fin n → ℝ))]
      fun _ ↦ S.expect ⟨X ⟨j + 1, hj⟩, hX ⟨j + 1, hj⟩⟩ := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let ℱ := coordFiltration n (j + 1)
  let Y : Ω → ℝ := X ⟨j + 1, hj⟩
  let hY : Y ∈ S.carrier := hX ⟨j + 1, hj⟩
  let μHi : ℝ := S.expect ⟨Y, hY⟩
  let coordX : (Fin n → ℝ) → ℝ := coordRV n ⟨j + 1, hj⟩
  let r : ℝ := 1 + α
  have hr1 : 1 ≤ r := by linarith
  have hcoordX_int : Integrable coordX μ := by
    obtain ⟨hri, _⟩ := integrable_abs_coordRV_rpow_of_mem_credalSet hS hX hP ⟨j + 1, hj⟩ hr1 hX_mom
    refine ((integrable_const (1 : ℝ)).add hri).mono'
      (measurable_coordRV n ⟨j + 1, hj⟩).aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    change |x ⟨j + 1, hj⟩| ≤ 1 + |x ⟨j + 1, hj⟩| ^ r
    rcases le_or_gt |x ⟨j + 1, hj⟩| 1 with h1 | h1
    · linarith [Real.rpow_nonneg (abs_nonneg (x ⟨j + 1, hj⟩)) r]
    · have hp1 : |x ⟨j + 1, hj⟩| ^ (1 : ℝ) ≤ |x ⟨j + 1, hj⟩| ^ r :=
        Real.rpow_le_rpow_of_exponent_le h1.le hr1
      rw [Real.rpow_one] at hp1
      linarith
  let Z : (Fin n → ℝ) → ℝ := fun x ↦ μ[coordX | ℱ] x - μHi
  suffices hZ : Z ≤ᵐ[μ] 0 by
    filter_upwards [hZ] with x hx
    exact sub_nonpos.mp hx
  rw [Filter.EventuallyLE, ae_iff]
  simp only [Pi.zero_apply, not_le]
  by_contra! hpos
  let B : Set (Fin n → ℝ) := {x | 0 < Z x}
  have hB_meas_ℱ : MeasurableSet[ℱ] B :=
    stronglyMeasurable_const.measurableSet_lt
      (stronglyMeasurable_condExp.sub stronglyMeasurable_const)
  obtain ⟨A, hA_meas, hB_eq⟩ := (measurableSet_coordFiltration_iff n (j + 1)).1 hB_meas_ℱ
  let ν : Measure (Fin (min (j + 1) n) → ℝ) :=
    @Measure.map (Fin n → ℝ) (Fin (min (j + 1) n) → ℝ) MeasurableSpace.pi MeasurableSpace.pi
      (coordProj n (j + 1)) μ
  have : IsFiniteMeasure ν :=
    @Measure.isFiniteMeasure_map (Fin n → ℝ) (Fin (min (j + 1) n) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi μ _ (coordProj n (j + 1))
  have hν_A : ν A = μ B := by
    rw [@Measure.map_apply (Fin n → ℝ) (Fin (min (j + 1) n) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi μ (coordProj n (j + 1))
      (measurable_coordProj n (j + 1)) A hA_meas, ← hB_eq]
  have hν_pos : ν A ≠ 0 := by rw [hν_A]; exact hpos
  obtain ⟨K, hKA, hK_comp, hνK⟩ :=
    hA_meas.exists_isCompact_lt_add (measure_ne_top ν A) hν_pos
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  let E : Set (Fin n → ℝ) := coordProj n (j + 1) ⁻¹' K
  have hE_sub : E ⊆ B := hB_eq ▸ Set.preimage_mono hKA
  have hE_meas_ℱ : MeasurableSet[ℱ] E :=
    (measurableSet_coordFiltration_iff n (j + 1)).2 ⟨K, hK_meas, rfl⟩
  have hE_pos : 0 < μ E := by
    have h1 : ν K = μ E := @Measure.map_apply (Fin n → ℝ) (Fin (min (j + 1) n) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi μ (coordProj n (j + 1))
      (measurable_coordProj n (j + 1)) K hK_meas
    rw [← h1]
    by_contra! h0
    rw [nonpos_iff_eq_zero.mp h0, zero_add] at hνK
    exact lt_irrefl _ hνK
  have hZ_pos_int : 0 < ∫ x in E, Z x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : E ⊆ Function.support Z ∩ E := fun x hx ↦ ⟨(hE_sub hx).ne', hx⟩
      exact lt_of_lt_of_le hE_pos (measure_mono hsub)
    · exact eventually_of_mem (ae_restrict_mem ((coordFiltration n).le (j + 1) E hE_meas_ℱ))
        fun x hx ↦ (hE_sub hx).le
    · exact (integrable_condExp.sub (integrable_const μHi)).integrableOn
  have hE_int_nonpos : ∫ x in E, (coordX x - μHi) ∂μ ≤ 0 := by
    let Yc : Ω → ℝ := fun ω ↦ Y ω - μHi
    have hYc : Yc ∈ S.carrier := S.carrier.sub_mem hY (hS.const_mem μHi)
    have hYc_exp : S.expect ⟨Yc, hYc⟩ = 0 := by
      have hYc_eq : (⟨Yc, hYc⟩ : S.carrier) = ⟨Y, hY⟩ - μHi • hS.unitRV := by
        ext ω; simp [Yc]
      rw [hYc_eq, hS.expect_sub_const, sub_self]
    have hYc_mom_eq : ∀ ω, |Yc ω| ^ (1 + α) ≤
        (2 : ℝ) ^ α * (|Y ω| ^ (1 + α) + |μHi| ^ (1 + α)) := fun ω ↦ by
      have h := abs_sub_rpow_le_two_rpow_mul (Y ω) μHi (1 + α) (by linarith)
      rwa [show (1 + α - 1 : ℝ) = α by ring] at h
    let domRV : S.carrier :=
      (2 : ℝ) ^ α • (⟨fun ω ↦ |Y ω| ^ (1 + α), hX_mom⟩ + (|μHi| ^ (1 + α)) • hS.unitRV)
    have hdom_nn : 0 ≤ S.expect domRV := by
      have h0 : (0 : S.carrier) ≤ domRV := fun ω ↦ by
        simp only [domRV, ZeroMemClass.coe_zero, Pi.zero_apply, Submodule.coe_smul_of_tower,
          Submodule.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS.unitRV_apply, mul_one]
        exact mul_nonneg (Real.rpow_nonneg zero_le_two α)
          (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      simpa only [hS.expect_zero] using hS.mono h0
    let M : ℝ := S.expect domRV
    have hmin_eq : min (j + 1) n = j + 1 := min_eq_left hj.le
    let K' : Set (Fin (min (j + 1) n) → ℝ) := K
    have hK'_comp : IsCompact K' := hK_comp
    let ψ : ℕ → (Fin (min (j + 1) n) → ℝ) → ℝ :=
      fun k u ↦ max (0 : ℝ) (1 - (k : ℝ) * Metric.infDist u K')
    have hψ_bl : ∀ k : ℕ, IsBoundedLipschitz (ψ k) :=
      fun k ↦ isBoundedLipschitz_compactCutoff K' k
    have hψ_bounds : ∀ (k : ℕ) (u : Fin (min (j + 1) n) → ℝ),
        0 ≤ ψ k u ∧ ψ k u ≤ 1 := fun k u ↦ by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have hk : 0 ≤ (k : ℝ) * Metric.infDist u K' :=
        mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg
      linarith
    have hψ_step : ∀ k : ℕ, ∫ x, ψ k (coordProj n (j + 1) x) * (coordX x - μHi) ∂μ ≤ 0 := by
      intro k
      let fN : ℕ → ℝ → ℝ := fun N t ↦ clampR (N : ℝ) (t - μHi)
      have hfN_bl : ∀ N : ℕ, IsBoundedLipschitz (fN N) := fun N ↦ by
        refine ⟨⟨(N : ℝ), fun t ↦ abs_clampR_le (Nat.cast_nonneg N) (t - μHi)⟩,
          ⟨1, zero_le_one, fun t₁ t₂ ↦ ?_⟩⟩
        rw [one_mul, Real.dist_eq]
        simpa only [sub_sub_sub_cancel_right] using
          abs_clampR_sub_clampR_le (N : ℝ) (t₁ - μHi) (t₂ - μHi)
      have hN_bound : ∀ N : ℕ, 1 ≤ N →
          ∫ x, ψ k (coordProj n (j + 1) x) * fN N (coordX x) ∂μ ≤ M / (N : ℝ) ^ α := by
        intro N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        let φprod : (Fin (j + 1) → ℝ) × ℝ → ℝ :=
          fun p ↦ ψ k (fun i : Fin (min (j + 1) n) ↦ p.1 (Fin.cast hmin_eq i)) * fN N p.2
        have hψ_cast : IsBoundedLipschitz (fun y : Fin (j + 1) → ℝ ↦
            ψ k (fun i : Fin (min (j + 1) n) ↦ y (Fin.cast hmin_eq i))) := by
          obtain ⟨⟨Bψ, hBψ⟩, ⟨Lψ, hLψ0, hLψ⟩⟩ := hψ_bl k
          refine ⟨⟨Bψ, fun y ↦ hBψ _⟩, ⟨Lψ, hLψ0, fun y₁ y₂ ↦ ?_⟩⟩
          refine (hLψ _ _).trans (mul_le_mul_of_nonneg_left ?_ hLψ0)
          rw [dist_pi_le_iff (dist_nonneg (x := y₁) (y := y₂))]
          intro i
          exact dist_le_pi_dist y₁ y₂ (Fin.cast hmin_eq i)
        have hφprod_bl : IsBoundedLipschitz φprod := isBoundedLipschitz_prodMul hψ_cast (hfN_bl N)
        let Φ : (Fin n → ℝ) → ℝ :=
          fun x ↦ φprod (fun m : Fin (j + 1) ↦ x ⟨m.1, Nat.lt_trans m.2 hj⟩, coordX x)
        have hΦ_eq : Φ = fun x ↦ ψ k (coordProj n (j + 1) x) * fN N (coordX x) := by
          ext x
          simp only [Φ, φprod, coordX, coordRV_apply]
          congr 2
        have hΦ_bl : IsBoundedLipschitz Φ := by
          obtain ⟨⟨BΦ, hBΦ⟩, ⟨LΦ, hLΦ0, hLΦ⟩⟩ := hφprod_bl
          refine ⟨⟨BΦ, fun x ↦ hBΦ _⟩, ⟨LΦ, hLΦ0, fun x y ↦ ?_⟩⟩
          refine (hLΦ _ _).trans (mul_le_mul_of_nonneg_left ?_ hLΦ0)
          rw [Prod.dist_eq]
          refine max_le ?_ ?_
          · rw [dist_pi_le_iff (dist_nonneg (x := x) (y := y))]
            intro m
            exact dist_le_pi_dist x y ⟨m.1, Nat.lt_trans m.2 hj⟩
          · exact dist_le_pi_dist x y ⟨j + 1, hj⟩
        have hP_le := integral_le_of_mem_credalSet hS hX hP hΦ_bl
        obtain ⟨hSlice, hJoint, hIter, hind_eq⟩ := hind φprod hφprod_bl
        have hΦ_S : (⟨fun ω ↦ Φ (fun i ↦ X i ω), hS.comp_mem hΦ_bl hX⟩ : S.carrier) =
            ⟨fun ω ↦ φprod (fun m : Fin (j + 1) ↦ X ⟨m.1, Nat.lt_trans m.2 hj⟩ ω, Y ω),
              hJoint⟩ := by
          ext ω; rfl
        have hfNY_mem : (fun ω ↦ fN N (Y ω)) ∈ S.carrier := hS.comp_one_mem (hfN_bl N) hY
        have hfNY_exp : S.expect ⟨fun ω ↦ fN N (Y ω), hfNY_mem⟩ ≤ M / (N : ℝ) ^ α := by
          let diffRV : S.carrier := ⟨fun ω ↦ fN N (Y ω) - Yc ω, S.carrier.sub_mem hfNY_mem hYc⟩
          have hpt : ∀ ω, diffRV.1 ω ≤ ((1 / (N : ℝ) ^ α) • domRV).1 ω := fun ω ↦ by
            simp only [diffRV, domRV, Submodule.coe_smul_of_tower, Submodule.coe_add,
              Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS.unitRV_apply, mul_one, fN]
            have h1 := (abs_le.mp
              (abs_clampR_sub_self_le_rpow_div hN_pos (by linarith : (1 : ℝ) < 1 + α) (Yc ω))).2
            rw [show (1 + α - 1 : ℝ) = α by ring] at h1
            have h2 := hYc_mom_eq ω
            have hdiv : |Yc ω| ^ (1 + α) / (N : ℝ) ^ α ≤
                ((2 : ℝ) ^ α * (|Y ω| ^ (1 + α) + |μHi| ^ (1 + α))) / (N : ℝ) ^ α :=
              div_le_div_of_nonneg_right h2 (by positivity)
            linarith [show ((2 : ℝ) ^ α * (|Y ω| ^ (1 + α) + |μHi| ^ (1 + α))) / (N : ℝ) ^ α =
              (1 / (N : ℝ) ^ α) * ((2 : ℝ) ^ α * (|Y ω| ^ (1 + α) + |μHi| ^ (1 + α))) by ring]
          have hmono := (hS.mono hpt).trans_eq
            (hS.smul_eq (1 / (N : ℝ) ^ α) (by positivity) domRV)
          have hsub := expect_sub_le hS ⟨fun ω ↦ fN N (Y ω), hfNY_mem⟩ ⟨Yc, hYc⟩
          have hdiff_eq : (⟨fun ω ↦ fN N (Y ω), hfNY_mem⟩ - ⟨Yc, hYc⟩ : S.carrier) = diffRV :=
            rfl
          rw [hdiff_eq] at hsub
          have hsum_fN : S.expect ⟨fun ω ↦ fN N (Y ω), hfNY_mem⟩ ≤
              S.expect ⟨Yc, hYc⟩ + (1 / (N : ℝ) ^ α) * M := by linarith
          rw [hYc_exp, zero_add] at hsum_fN
          exact hsum_fN.trans_eq (by ring)
        let cN : ℝ := max (S.expect ⟨fun ω ↦ fN N (Y ω), hfNY_mem⟩) 0
        have hcN_nn : 0 ≤ cN := le_max_right _ _
        have hiter_le : S.expect ⟨fun ω ↦ S.expect
            ⟨fun ω' ↦ φprod (fun m : Fin (j + 1) ↦ X ⟨m.1, Nat.lt_trans m.2 hj⟩ ω, Y ω'),
              hSlice _⟩, hIter⟩ ≤ cN := by
          have hpt : ∀ ω, S.expect
              ⟨fun ω' ↦ φprod (fun m : Fin (j + 1) ↦ X ⟨m.1, Nat.lt_trans m.2 hj⟩ ω, Y ω'),
                hSlice _⟩ ≤ (cN • hS.unitRV).1 ω := fun ω ↦ by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
              hS.unitRV_apply, mul_one]
            let w : ℝ := ψ k
              (fun i : Fin (min (j + 1) n) ↦ X ⟨(Fin.cast hmin_eq i).1,
                Nat.lt_trans (Fin.cast hmin_eq i).2 hj⟩ ω)
            have hw0 : 0 ≤ w := (hψ_bounds k _).1
            have hw1 : w ≤ 1 := (hψ_bounds k _).2
            have hslice_eq : (⟨fun ω' ↦ φprod
                (fun m : Fin (j + 1) ↦ X ⟨m.1, Nat.lt_trans m.2 hj⟩ ω, Y ω'),
                hSlice _⟩ : S.carrier) =
                w • ⟨fun ω' ↦ fN N (Y ω'), hfNY_mem⟩ := by
              ext ω'; rfl
            rw [hslice_eq, hS.smul_eq w hw0 ⟨fun ω' ↦ fN N (Y ω'), hfNY_mem⟩]
            calc w * S.expect ⟨fun ω' ↦ fN N (Y ω'), hfNY_mem⟩
                ≤ w * cN := mul_le_mul_of_nonneg_left (le_max_left _ _) hw0
              _ ≤ 1 * cN := mul_le_mul_of_nonneg_right hw1 hcN_nn
              _ = cN := one_mul cN
          exact (hS.mono hpt).trans_eq (by
            have hsm : (cN • hS.unitRV : S.carrier) = ⟨fun _ ↦ cN, hS.const_mem cN⟩ := by
              ext ω; simp
            rw [hsm, hS.expect_const])
        have hcN_le : cN ≤ M / (N : ℝ) ^ α := max_le hfNY_exp (by positivity)
        rw [← hΦ_eq]
        exact hP_le.trans (by rw [hΦ_S, hind_eq]; exact hiter_le.trans hcN_le)
      have hdom_int : Integrable (fun x : Fin n → ℝ ↦ |coordX x - μHi|) μ :=
        hcoordX_int.sub (integrable_const μHi) |>.abs
      have hlim_int : Tendsto (fun N : ℕ ↦ ∫ x, ψ k (coordProj n (j + 1) x) * fN N (coordX x) ∂μ)
          atTop (𝓝 (∫ x, ψ k (coordProj n (j + 1) x) * (coordX x - μHi) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |coordX x - μHi|)
          (fun N ↦ (((hψ_bl k).continuous.measurable.comp (measurable_coordProj n (j + 1))).mul
            ((hfN_bl N).continuous.measurable.comp
              (measurable_coordRV n ⟨j + 1, hj⟩))).aestronglyMeasurable)
          hdom_int (fun N ↦ ae_of_all μ fun x ↦ ?_) (ae_of_all μ fun x ↦ ?_)
        · rw [Real.norm_eq_abs, abs_mul]
          have h1 : |ψ k (coordProj n (j + 1) x)| ≤ 1 := by
            have hb := hψ_bounds k (coordProj n (j + 1) x)
            exact abs_le.mpr ⟨by linarith, hb.2⟩
          have h2 : |fN N (coordX x)| ≤ |coordX x - μHi| := by
            simp only [fN, clampR_apply]
            rcases le_or_gt (coordX x - μHi) 0 with ht | ht
            · rw [min_eq_right (by linarith : coordX x - μHi ≤ (N : ℝ)), abs_of_nonpos ht]
              rcases le_total (-(N : ℝ)) (coordX x - μHi) with hN | hN
              · rw [max_eq_right hN, abs_of_nonpos ht]
              · rw [max_eq_left hN, abs_of_nonpos (by linarith : -(N : ℝ) ≤ 0)]; linarith
            · rw [abs_of_pos ht]
              rcases le_total (coordX x - μHi) (N : ℝ) with hN | hN
              · rw [min_eq_right hN, max_eq_right (by linarith), abs_of_pos ht]
              · rw [min_eq_left hN, max_eq_right (by linarith : -(N : ℝ) ≤ (N : ℝ)),
                  abs_of_nonneg (Nat.cast_nonneg N)]
                exact hN
          calc |ψ k (coordProj n (j + 1) x)| * |fN N (coordX x)|
              ≤ 1 * |coordX x - μHi| := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = |coordX x - μHi| := one_mul _
        · obtain ⟨N₀, hN₀⟩ := exists_nat_ge |coordX x - μHi|
          refine (tendsto_const_nhds
            (x := ψ k (coordProj n (j + 1) x) * (coordX x - μHi))).congr' ?_
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have hx : |coordX x - μHi| ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
          simp only [fN, clampR_eq_self hx]
      have hlim_rhs : Tendsto (fun N : ℕ ↦ M / (N : ℝ) ^ α) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
      exact le_of_tendsto_of_tendsto hlim_int hlim_rhs
        (eventually_atTop.mpr ⟨1, fun N hN ↦ hN_bound N hN⟩)
    have hK'_ne : K'.Nonempty := by
      by_contra hK_empty
      dsimp only [E, K'] at hE_pos hK_empty
      rw [Set.not_nonempty_iff_eq_empty.mp hK_empty, Set.preimage_empty, measure_empty] at hE_pos
      exact lt_irrefl _ hE_pos
    have hlim_E : Tendsto (fun k : ℕ ↦ ∫ x, ψ k (coordProj n (j + 1) x) * (coordX x - μHi) ∂μ)
        atTop (𝓝 (∫ x in E, (coordX x - μHi) ∂μ)) := by
      have hind_eq : ∫ x in E, (coordX x - μHi) ∂μ =
          ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x * (coordX x - μHi) ∂μ := by
        rw [← integral_indicator ((coordFiltration n).le (j + 1) E hE_meas_ℱ)]
        congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [hind_eq]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |coordX x - μHi|)
        (fun k ↦ (((hψ_bl k).continuous.measurable.comp (measurable_coordProj n (j + 1))).mul
          ((measurable_coordRV n ⟨j + 1, hj⟩).sub_const μHi)).aestronglyMeasurable)
        (hcoordX_int.sub (integrable_const μHi) |>.abs)
        (fun k ↦ ae_of_all μ fun x ↦ ?_) (ae_of_all μ fun x ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |ψ k (coordProj n (j + 1) x)| ≤ 1 := by
          have hb := hψ_bounds k (coordProj n (j + 1) x)
          exact abs_le.mpr ⟨by linarith, hb.2⟩
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (abs_nonneg (coordX x - μHi))
      · refine Tendsto.mul_const (coordX x - μHi) ?_
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]
          have hxK' : coordProj n (j + 1) x ∈ K' := hx
          have hdist : Metric.infDist (coordProj n (j + 1) x) K' = 0 :=
            Metric.infDist_zero_of_mem hxK'
          have hconst : ∀ k : ℕ, ψ k (coordProj n (j + 1) x) = 1 := fun k ↦ by
            simp only [ψ, hdist, mul_zero, sub_zero, max_eq_right zero_le_one]
          simp only [hconst, tendsto_const_nhds]
        · rw [Set.indicator_of_notMem hx]
          have hxK' : coordProj n (j + 1) x ∉ K' := hx
          have hdist_pos : 0 < Metric.infDist (coordProj n (j + 1) x) K' :=
            (hK'_comp.isClosed.notMem_iff_infDist_pos hK'_ne).mp hxK'
          obtain ⟨K₀, hK₀⟩ := exists_nat_ge
            (1 / Metric.infDist (coordProj n (j + 1) x) K')
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K₀] with k hk
          have hle : (1 : ℝ) ≤ (k : ℝ) * Metric.infDist (coordProj n (j + 1) x) K' := by
            have hk' := hK₀.trans (Nat.cast_le.mpr hk)
            rw [div_le_iff₀ hdist_pos] at hk'
            exact hk'
          symm
          exact max_eq_left (by linarith)
    exact le_of_tendsto hlim_E (Eventually.of_forall hψ_step)
  have hcond_eq : ∫ x in E, μ[coordX | coordFiltration n (j + 1)] x ∂μ =
      ∫ x in E, coordX x ∂μ :=
    setIntegral_condExp ((coordFiltration n).le (j + 1)) hcoordX_int hE_meas_ℱ
  have hsub_eq : ∫ x in E, Z x ∂μ = ∫ x in E, (coordX x - μHi) ∂μ := by
    change ∫ x in E, (μ[coordX | coordFiltration n (j + 1)] x - μHi) ∂μ =
      ∫ x in E, (coordX x - μHi) ∂μ
    rw [MeasureTheory.integral_sub
        (integrable_condExp (m := coordFiltration n (j + 1)) (μ := μ)
          (f := coordX)).integrableOn
        (integrable_const μHi).integrableOn,
      MeasureTheory.integral_sub hcoordX_int.integrableOn (integrable_const μHi).integrableOn,
      hcond_eq]
  linarith

/-- **Proposition 2.1 (Eq. (7))**: If `X_{j+1}` is independent of
`(X_0, …, X_j)` and `𝔼̂[|X_{j+1}|^{1+α}] < ∞` for some `α > 0`, then for every
`P ∈ credalSet S X`,
`-𝔼̂[-X_{j+1}] ≤ E_P[coordX_{j+1} | ℱ_{j+1}] ≤ 𝔼̂[X_{j+1}]` `P`-almost surely. -/
theorem condExp_coordRV_mem_Icc {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {j : ℕ} (hj : j + 1 < n)
    (hind : IsIndependentOf S
      (fun ω (k : Fin (j + 1)) ↦ X ⟨k.1, Nat.lt_trans k.2 hj⟩ ω) (X ⟨j + 1, hj⟩))
    {α : ℝ} (hα : 0 < α)
    (hX_mom : (fun ω ↦ |X ⟨j + 1, hj⟩ ω| ^ (1 + α)) ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X) :
    (fun _ ↦ -S.expect ⟨fun ω ↦ -X ⟨j + 1, hj⟩ ω,
        S.carrier.neg_mem (hX ⟨j + 1, hj⟩)⟩) ≤ᵐ[
        (P : Measure (Fin n → ℝ))]
      (P : Measure (Fin n → ℝ))[coordRV n ⟨j + 1, hj⟩ | coordFiltration n (j + 1)] ∧
    (P : Measure (Fin n → ℝ))[coordRV n ⟨j + 1, hj⟩ | coordFiltration n (j + 1)] ≤ᵐ[
        (P : Measure (Fin n → ℝ))]
      (fun _ ↦ S.expect ⟨X ⟨j + 1, hj⟩, hX ⟨j + 1, hj⟩⟩) := by
  refine ⟨?_, condExp_coordRV_le_of_independent hS hX hj hind hα hX_mom hP⟩
  let negX : Fin n → Ω → ℝ := fun i ω ↦ -X i ω
  have hnegX : ∀ i, negX i ∈ S.carrier := fun i ↦ S.carrier.neg_mem (hX i)
  have hneg_ind : IsIndependentOf S
      (fun ω (k : Fin (j + 1)) ↦ negX ⟨k.1, Nat.lt_trans k.2 hj⟩ ω) (negX ⟨j + 1, hj⟩) := by
    intro φ hφ
    let ψ : (Fin (j + 1) → ℝ) × ℝ → ℝ := fun p ↦ φ (fun k ↦ -p.1 k, -p.2)
    have hψ : IsBoundedLipschitz ψ := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
      refine ⟨⟨B, fun p ↦ hB _⟩, ⟨L, hL0, fun p q ↦ ?_⟩⟩
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le (le_max_of_le_left ?_) (le_max_of_le_right ?_)
      · rw [dist_pi_le_iff (dist_nonneg (x := p.1) (y := q.1))]
        intro k
        rw [Real.dist_eq, show -p.1 k - -q.1 k = -(p.1 k - q.1 k) by ring, abs_neg]
        exact dist_le_pi_dist p.1 q.1 k
      · rw [Real.dist_eq, Real.dist_eq, show -p.2 - -q.2 = -(p.2 - q.2) by ring, abs_neg]
    obtain ⟨hSlice, hJoint, hIter, hind_eq⟩ := hind ψ hψ
    have hSlice' : ∀ x : Fin (j + 1) → ℝ, (fun ω ↦ φ (x, negX ⟨j + 1, hj⟩ ω)) ∈ S.carrier :=
      fun x ↦ by simpa only [ψ, neg_neg] using hSlice (fun k ↦ -x k)
    exact ⟨hSlice', hJoint, hIter, hind_eq⟩
  have hneg_mom : (fun ω ↦ |negX ⟨j + 1, hj⟩ ω| ^ (1 + α)) ∈ S.carrier := by
    simpa only [negX, abs_neg] using hX_mom
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ -x i
  have hT_cont : Continuous T := continuous_pi fun i ↦ (continuous_apply i).neg
  let Q : ProbabilityMeasure (Fin n → ℝ) := P.map T
  have hQ_mem : Q ∈ credalSet S negX := by
    intro φ hφ hmem
    let ψ : (Fin n → ℝ) → ℝ := fun x ↦ φ (T x)
    have hψ : IsBoundedLipschitz ψ := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
      refine ⟨⟨B, fun x ↦ hB (T x)⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
      refine (hL (T x) (T y)).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [dist_pi_le_iff (dist_nonneg (x := x) (y := y))]
      intro i
      rw [Real.dist_eq]
      simp only [T, show -x i - -y i = -(x i - y i) by ring, abs_neg]
      exact dist_le_pi_dist x y i
    have hint_eq : ∫ x, φ x ∂(Q : Measure (Fin n → ℝ)) =
        ∫ x, ψ x ∂(P : Measure (Fin n → ℝ)) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hT_cont.aemeasurable hφ.continuous.aestronglyMeasurable]
    rw [hint_eq]
    exact (integral_le_of_mem_credalSet hS hX hP hψ).trans_eq (congrArg S.expect rfl)
  have hQ_ub := condExp_coordRV_le_of_independent hS hnegX hj hneg_ind hα hneg_mom hQ_mem
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let coordX : (Fin n → ℝ) → ℝ := coordRV n ⟨j + 1, hj⟩
  let lo : ℝ := -S.expect ⟨fun ω ↦ -X ⟨j + 1, hj⟩ ω,
    S.carrier.neg_mem (hX ⟨j + 1, hj⟩)⟩
  have hcoordX_int : Integrable coordX μ := by
    obtain ⟨hri, _⟩ := integrable_abs_coordRV_rpow_of_mem_credalSet hS hX hP ⟨j + 1, hj⟩
      (by linarith) hX_mom
    refine ((integrable_const (1 : ℝ)).add hri).mono'
      (measurable_coordRV n ⟨j + 1, hj⟩).aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    change |x ⟨j + 1, hj⟩| ≤ 1 + |x ⟨j + 1, hj⟩| ^ (1 + α)
    rcases le_or_gt |x ⟨j + 1, hj⟩| 1 with h1 | h1
    · linarith [Real.rpow_nonneg (abs_nonneg (x ⟨j + 1, hj⟩)) (1 + α)]
    · have hp1 : |x ⟨j + 1, hj⟩| ^ (1 : ℝ) ≤ |x ⟨j + 1, hj⟩| ^ (1 + α) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      rw [Real.rpow_one] at hp1
      linarith
  have hm : coordFiltration n (j + 1) ≤ (MeasurableSpace.pi : MeasurableSpace (Fin n → ℝ)) :=
    (coordFiltration n).le (j + 1)
  have hQ_meas : (Q : Measure (Fin n → ℝ)) = μ.map T := rfl
  have hQ_coordX_int : Integrable coordX (Q : Measure (Fin n → ℝ)) := by
    rw [hQ_meas, integrable_map_measure
      (measurable_coordRV n ⟨j + 1, hj⟩).aestronglyMeasurable hT_cont.aemeasurable]
    exact hcoordX_int.neg
  have hQ_ub' : (Q : Measure (Fin n → ℝ))[coordX | coordFiltration n (j + 1)] ≤ᵐ[
      (Q : Measure (Fin n → ℝ))]
      fun _ ↦ S.expect ⟨negX ⟨j + 1, hj⟩, hnegX ⟨j + 1, hj⟩⟩ := hQ_ub
  have htrim : (fun _ ↦ lo) ≤ᵐ[μ.trim hm] μ[coordX | coordFiltration n (j + 1)] := by
    refine ae_le_of_forall_setIntegral_le
      ((integrable_const lo).trim hm stronglyMeasurable_const)
      (integrable_condExp.trim hm stronglyMeasurable_condExp) fun s hs _ ↦ ?_
    rw [← setIntegral_trim hm stronglyMeasurable_const hs,
      ← setIntegral_trim hm stronglyMeasurable_condExp hs,
      setIntegral_condExp hm hcoordX_int hs]
    obtain ⟨A, hA_meas, rfl⟩ := (measurableSet_coordFiltration_iff n (j + 1)).1 hs
    let Tproj : (Fin (min (j + 1) n) → ℝ) → (Fin (min (j + 1) n) → ℝ) := fun y k ↦ -y k
    have hTproj_cont : Continuous Tproj := continuous_pi fun k ↦ (continuous_apply k).neg
    have hA'_meas : MeasurableSet (Tproj ⁻¹' A) := hA_meas.preimage hTproj_cont.measurable
    let s' : Set (Fin n → ℝ) := coordProj n (j + 1) ⁻¹' (Tproj ⁻¹' A)
    have hs'_ℱ : MeasurableSet[coordFiltration n (j + 1)] s' :=
      (measurableSet_coordFiltration_iff n (j + 1)).2 ⟨Tproj ⁻¹' A, hA'_meas, rfl⟩
    have hs' : MeasurableSet s' := hm s' hs'_ℱ
    have hpre : T ⁻¹' s' = coordProj n (j + 1) ⁻¹' A := by
      ext x
      have hcoord : Tproj (coordProj n (j + 1) (T x)) = coordProj n (j + 1) x := by
        ext k; simp [Tproj, T, coordProj_apply]
      simp only [s', Set.mem_preimage, hcoord]
    have hint_Q : ∫ x in s', coordX x ∂(Q : Measure (Fin n → ℝ)) ≤
        ∫ x in s', S.expect ⟨negX ⟨j + 1, hj⟩, hnegX ⟨j + 1, hj⟩⟩
          ∂(Q : Measure (Fin n → ℝ)) := by
      rw [← setIntegral_condExp hm hQ_coordX_int hs'_ℱ]
      exact setIntegral_mono_ae
        (integrable_condExp (m := coordFiltration n (j + 1))
          (μ := (Q : Measure (Fin n → ℝ))) (f := coordX)).integrableOn
        (integrable_const _).integrableOn hQ_ub'
    have hcoordX_map : ∫ x in s', coordX x ∂(Q : Measure (Fin n → ℝ)) =
        -∫ x in coordProj n (j + 1) ⁻¹' A, coordX x ∂μ := by
      rw [hQ_meas, setIntegral_map hs' (measurable_coordRV n ⟨j + 1, hj⟩).aestronglyMeasurable
        hT_cont.aemeasurable, hpre]
      simp_rw [coordX, coordRV_apply, T, integral_neg]
    have hconst_map :
        ∫ x in s', S.expect ⟨negX ⟨j + 1, hj⟩, hnegX ⟨j + 1, hj⟩⟩
          ∂(Q : Measure (Fin n → ℝ)) = -(lo * μ.real (coordProj n (j + 1) ⁻¹' A)) := by
      rw [setIntegral_const, smul_eq_mul]
      have hmeas_eq : (Q : Measure (Fin n → ℝ)).real s' = μ.real (coordProj n (j + 1) ⁻¹' A) := by
        rw [Measure.real_def, Measure.real_def, hQ_meas, Measure.map_apply hT_cont.measurable hs',
          hpre]
      rw [hmeas_eq]
      have hneg_lo : S.expect ⟨negX ⟨j + 1, hj⟩, hnegX ⟨j + 1, hj⟩⟩ = -lo := by
        dsimp only [lo]; rw [neg_neg]
      rw [hneg_lo]
      ring
    rw [hcoordX_map, hconst_map] at hint_Q
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  exact ae_le_of_ae_le_trim htrim

/-- At coordinate `0` (`ℱ_0 = ⊥`), `E_P[coordX_0 | ℱ_0] = E_P[coordX_0]` lies in
`[-𝔼̂[-X_0], 𝔼̂[X_0]]` `P`-almost surely. -/
theorem condExp_coordRV_zero_mem_Icc {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} (h0 : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X) :
    (fun _ ↦ -S.expect ⟨fun ω ↦ -X ⟨0, h0⟩ ω,
        S.carrier.neg_mem (hX ⟨0, h0⟩)⟩) ≤ᵐ[
        (P : Measure (Fin n → ℝ))]
      (P : Measure (Fin n → ℝ))[coordRV n ⟨0, h0⟩ | coordFiltration n 0] ∧
    (P : Measure (Fin n → ℝ))[coordRV n ⟨0, h0⟩ | coordFiltration n 0] ≤ᵐ[
        (P : Measure (Fin n → ℝ))]
      (fun _ ↦ S.expect ⟨X ⟨0, h0⟩, hX ⟨0, h0⟩⟩) := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  let coordX : (Fin n → ℝ) → ℝ := coordRV n ⟨0, h0⟩
  have hcoordX_lip : IsLipschitz coordX := ⟨1, zero_le_one, fun x y ↦ by
    rw [one_mul]
    exact dist_le_pi_dist x y ⟨0, h0⟩⟩
  have hnegcoordX_lip : IsLipschitz (fun x ↦ -coordX x) := by
    simpa only [neg_one_mul] using hcoordX_lip.const_mul (-1)
  obtain ⟨_, h_ub⟩ :=
    integrable_and_integral_le_of_isLipschitz hS hX hP hr hXr hcoordX_lip (hX ⟨0, h0⟩)
  obtain ⟨_, h_lb⟩ :=
    integrable_and_integral_le_of_isLipschitz hS hX hP hr hXr hnegcoordX_lip
      (S.carrier.neg_mem (hX ⟨0, h0⟩))
  rw [integral_neg] at h_lb
  have hce_bot : μ[coordX | coordFiltration n 0] =ᵐ[μ] fun _ ↦ ∫ x, coordX x ∂μ := by
    have heq : (coordFiltration n 0 : MeasurableSpace (Fin n → ℝ)) = ⊥ :=
      coordFiltration_zero_eq_bot n
    rw [heq]
    exact Eventually.of_forall <| congr_fun (condExp_bot coordX)
  refine ⟨?_, ?_⟩
  · filter_upwards [hce_bot] with x hx
    rw [hx]
    have h1 : S.expect ⟨fun ω ↦ -coordX fun i ↦ X i ω,
        S.carrier.neg_mem (hX ⟨0, h0⟩)⟩ =
        S.expect ⟨fun ω ↦ -X ⟨0, h0⟩ ω, S.carrier.neg_mem (hX ⟨0, h0⟩)⟩ := rfl
    linarith
  · filter_upwards [hce_bot] with x hx
    rw [hx]
    exact h_ub

/-- Unified conditional expectation interval bound for every coordinate `i : Fin n` of a
sequentially independent sequence `{X_k}_{k ≥ 0}` with `sup_k 𝔼̂[|X_k|^r] < ∞` (`r > 1`). -/
theorem condExp_coordRV_mem_Icc_of_seq {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier) (hX_ind : IsSeqIndependent S X)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    (n : ℕ) {P : ProbabilityMeasure (Fin n → ℝ)}
    (hP : P ∈ credalSet S (fun (i : Fin n) ω ↦ X i.1 ω)) (i : Fin n) :
    (fun _ ↦ -S.expect ⟨fun ω ↦ -X i.1 ω,
        S.carrier.neg_mem (hX i.1)⟩) ≤ᵐ[
        (P : Measure (Fin n → ℝ))]
      (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] ∧
    (P : Measure (Fin n → ℝ))[coordRV n i | coordFiltration n i.1] ≤ᵐ[
        (P : Measure (Fin n → ℝ))]
      (fun _ ↦ S.expect ⟨X i.1, hX i.1⟩) := by
  let Xn : Fin n → Ω → ℝ := fun k ω ↦ X k.1 ω
  have hXn : ∀ k, Xn k ∈ S.carrier := fun k ↦ hX k.1
  have hXnr : ∀ k, (fun ω ↦ |Xn k ω| ^ r) ∈ S.carrier := fun k ↦ hXr k.1
  rcases i with ⟨_ | j, hj⟩
  · exact condExp_coordRV_zero_mem_Icc hS hj hXn hr hXnr hP
  · have hα : 0 < r - 1 := by linarith
    have hm : (fun ω ↦ |Xn ⟨j + 1, hj⟩ ω| ^ (1 + (r - 1))) ∈ S.carrier := by
      simpa only [add_sub_cancel] using hXnr ⟨j + 1, hj⟩
    have hind : IsIndependentOf S
        (fun ω (k : Fin (j + 1)) ↦ Xn ⟨k.1, Nat.lt_trans k.2 hj⟩ ω) (Xn ⟨j + 1, hj⟩) := by
      simpa only [Xn] using hX_ind (j + 1) (Nat.succ_pos j)
    exact condExp_coordRV_mem_Icc hS hXn hj hind hα hm hP

end Papers.arxiv_2107_02465
