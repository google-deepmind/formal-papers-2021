module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.ContinuousCell
public import Papers.arxiv_2106_00953.EffectiveDiffusivityIto
public import Papers.arxiv_2106_00953.EffectiveDiffusivityMoments

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 4.8 (`thm:convergence`): Effective Diffusivity Convergence for `arxiv-2106.00953`

This module completes Section 4.4 (`sec:EstimateEffectiveDiffusivity`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`), proving **Theorem 4.8
(`thm:convergence`, line 675)** together with Remarks 4.3–4.4 at lines 738–745:

1. **Cesàro periodic ergodic averaging**: `tendsto_cesaro_periodic` proves that time-averages of
   continuous space-time observables along `schemePath2D` converge as `n → ∞` to the discrete
   time-average over `{r / N : r < N}` of spatial Haar integrals, via
   `multiStepKernel2D_mixing_decay` and `Filter.Tendsto.cesaro`.
2. **Space-time Riemann quadrature**: `abs_riemann_sum_spaceTime_sub_integral_le` bounds the
   discretization error between the `N`-slice Riemann sum and the space-time torus integral of a
   smooth observable by `O(1 / N)`.
3. **Theorem 4.8 & Remarks 4.3–4.4 (lines 738–745)**: `effectiveDiffusivity_component_convergence`,
   `theorem_4_4`, `theorem_4_4_centered` (Eq. (8) Lagrangian diffusivity),
   `remark_4_3_eulerDiffusivity_eq` (`D^E_{11}` bridge), and
   `remark_4_4_second_component_convergence`.

## Main declarations

* `Papers.«arxiv-2106.00953».tendsto_cesaro_periodic`
* `Papers.«arxiv-2106.00953».abs_riemann_sum_spaceTime_sub_integral_le`
* `Papers.«arxiv-2106.00953».effectiveDiffusivity_component_convergence`,
  `Papers.«arxiv-2106.00953».theorem_4_4`,
  `Papers.«arxiv-2106.00953».theorem_4_4_centered`
* `Papers.«arxiv-2106.00953».remark_4_3_eulerDiffusivity_eq`,
  `Papers.«arxiv-2106.00953».remark_4_4_second_component_convergence`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.4 (`sec:EstimateEffectiveDiffusivity`), Theorem 4.8 (`thm:convergence`, line 675),
  and Remarks 4.3–4.4 at lines 738–745.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section CesaroAndQuadrature

private abbrev probP2D : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)

private lemma coe_nat_unitAddCircle (m : ℕ) : (((m : ℕ) : ℝ) : UnitAddCircle) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [QuotientAddGroup.mk_add, ih, AddCircle.coe_period 1, add_zero]

private lemma tendsto_periodic_cesaro {N : ℕ} (hN : 0 < N) (L : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, L (k % N)) / (n : ℝ)) atTop
      (𝓝 ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N, L r)) := by
  let S : ℝ := ∑ r ∈ Finset.range N, L r
  let B : ℝ := ∑ r ∈ Finset.range N, |L r|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hblock : ∀ q : ℕ, ∑ k ∈ Finset.range (q * N), L (k % N) = (q : ℝ) * S := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have htail : ∑ r ∈ Finset.range N, L ((q * N + r) % N) = S :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      rw [htail]
      push_cast
      ring
  have hS_le : |S| ≤ B := Finset.abs_sum_le_sum_abs _ _
  have hbd : ∀ n ≥ 1,
      |(∑ k ∈ Finset.range n, L (k % N)) / (n : ℝ) - (1 / (N : ℝ)) * S| ≤
        (2 * B) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let q : ℕ := n / N
    let r₀ : ℕ := n % N
    have hdiv : q * N + r₀ = n := by
      dsimp only [q, r₀]; rw [add_comm, Nat.mul_comm, Nat.mod_add_div]
    have hsum_eq : ∑ k ∈ Finset.range n, L (k % N) =
        (q : ℝ) * S + ∑ r ∈ Finset.range r₀, L r := by
      conv_lhs => rw [← hdiv, Finset.sum_range_add, hblock]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r < N := (Finset.mem_range.mp hr).trans (Nat.mod_lt n hN)
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrN]
    have hn_real : (n : ℝ) = (q : ℝ) * (N : ℝ) + (r₀ : ℝ) := by exact_mod_cast hdiv.symm
    have hdiff_eq : (∑ k ∈ Finset.range n, L (k % N)) / (n : ℝ) - (1 / (N : ℝ)) * S =
        (∑ r ∈ Finset.range r₀, L r - ((r₀ : ℝ) / (N : ℝ)) * S) / (n : ℝ) := by
      rw [hsum_eq]
      have hqN : (q : ℝ) = ((n : ℝ) - (r₀ : ℝ)) / (N : ℝ) := by
        field_simp [hNpos.ne']; linarith
      rw [hqN]
      field_simp [hn_pos.ne', hNpos.ne']
      ring
    have hrem_le : |∑ r ∈ Finset.range r₀, L r| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
      exact Finset.range_mono (Nat.mod_lt n hN).le
    have hr₀_le : (r₀ : ℝ) / (N : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Nat.mod_lt n hN).le) hNpos.le
    have hnum_le : |∑ r ∈ Finset.range r₀, L r - ((r₀ : ℝ) / (N : ℝ)) * S| ≤ 2 * B := by
      calc |∑ r ∈ Finset.range r₀, L r - ((r₀ : ℝ) / (N : ℝ)) * S|
          ≤ |∑ r ∈ Finset.range r₀, L r| + |((r₀ : ℝ) / (N : ℝ)) * S| := abs_sub _ _
        _ = |∑ r ∈ Finset.range r₀, L r| + ((r₀ : ℝ) / (N : ℝ)) * |S| := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
        _ ≤ B + 1 * B := add_le_add hrem_le (mul_le_mul hr₀_le hS_le (abs_nonneg _) zero_le_one)
        _ = 2 * B := by ring
    rw [hdiff_eq, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hnum_le hn_pos.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ by simpa only [Real.norm_eq_abs] using hbd n hn)
    (tendsto_const_div_atTop_nhds_zero_nat (2 * B))

/-- **Cesàro periodic ergodic averaging** along `schemePath2D`: for any continuous space-time
observable `Φ : SpaceTimeTorus 2 → ℝ`, fixed `0 < N`, `offset : ℝ`, and initial condition `x₀`,
the Cesàro average of `𝔼[Φ((k / N + offset, X^k))]` converges as `n → ∞` to the discrete time
average over `{r / N : r < N}` of spatial Haar integrals. -/
theorem tendsto_cesaro_periodic (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (offset : ℝ) (x₀ : Fin 2 → ℝ) {Φ : SpaceTimeTorus 2 → ℝ} (hΦ : Continuous Φ) :
    Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range n,
          ∫ ξ, Φ (spaceTimeLift ((k : ℝ) * (1 / (N : ℝ)) + offset)
            (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ k))
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) / (n : ℝ))
      atTop
      (𝓝 ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        ∫ y : UnitAddTorus (Fin 2),
          Φ ((((r : ℝ) * (1 / (N : ℝ)) + offset : ℝ) : UnitAddCircle), y) ∂volume)) := by
  let dt : ℝ := 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let x₀_tor : UnitAddTorus (Fin 2) := fun i ↦ (x₀ i : UnitAddCircle)
  let L : ℕ → ℝ := fun r ↦
    ∫ y : UnitAddTorus (Fin 2), Φ ((((r : ℝ) * dt + offset : ℝ) : UnitAddCircle), y) ∂volume
  let I : ℕ → ℝ := fun k ↦
    ∫ ξ, Φ (spaceTimeLift ((k : ℝ) * dt + offset) (schemePath2D v σ dt ξ x₀ k)) ∂probP2D
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hΦ_bd : ∀ p : SpaceTimeTorus 2, |Φ p| ≤ M := fun p ↦
    (Real.norm_eq_abs _ ▸ hM₀ p (mem_univ p)).trans (le_max_left _ _)
  have hL_bd : ∀ r : ℕ, |L r| ≤ M := fun r ↦ by
    dsimp only [L]
    have h1 :
        ‖∫ y : UnitAddTorus (Fin 2),
          Φ ((((r : ℝ) * dt + offset : ℝ) : UnitAddCircle), y) ∂volume‖ ≤
          M * (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hΦ_bd _)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h1
  have hmod_time : ∀ k : ℕ,
      (((k : ℝ) * dt + offset : ℝ) : UnitAddCircle) =
        ((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle) := fun k ↦ by
    have hk : (k : ℝ) = ((k / N : ℕ) : ℝ) * (N : ℝ) + ((k % N : ℕ) : ℝ) := by
      have : k = (k / N) * N + k % N := by rw [add_comm, Nat.mul_comm, Nat.mod_add_div]
      exact_mod_cast this
    have hmul : (k : ℝ) * dt + offset =
        ((k / N : ℕ) : ℝ) + (((k % N : ℕ) : ℝ) * dt + offset) := by
      rw [hk]; dsimp only [dt]; field_simp [hNpos.ne']; ring
    rw [hmul, QuotientAddGroup.mk_add, coe_nat_unitAddCircle, zero_add]
  have hI_eq : ∀ k : ℕ,
      I k = ∫ y : UnitAddTorus (Fin 2),
        Φ (((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ dt 0 k x₀_tor) := fun k ↦ by
    dsimp only [I]
    have hlaw : probP2D.map
        (fun ξ : ℕ → Fin 2 → ℝ ↦ fun i : Fin 2 ↦ (schemePath2D v σ dt ξ x₀ k i : UnitAddCircle)) =
        multiStepKernel2D v σ dt 0 k x₀_tor := by
      simp_rw [schemePath2D_def]
      simpa only [AddCircle.coe_zero] using schemePath2DFrom_law v σ dt 0 x₀ k
    have hmeas : Measurable
        (fun ξ : ℕ → Fin 2 → ℝ ↦
          fun i : Fin 2 ↦ (schemePath2D v σ dt ξ x₀ k i : UnitAddCircle)) := by
      simp_rw [schemePath2D_def]
      exact measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply i).comp (measurable_schemePath2DFrom v σ dt 0 x₀ k))
    have hcont : AEStronglyMeasurable
        (fun y : UnitAddTorus (Fin 2) ↦
          Φ (((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle), y))
        (probP2D.map fun ξ ↦ fun i ↦ (schemePath2D v σ dt ξ x₀ k i : UnitAddCircle)) :=
      (hΦ.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    have hmap := integral_map hmeas.aemeasurable hcont
    rw [hlaw] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [spaceTimeLift_apply, hmod_time k]
  obtain ⟨hρ_pos, _, hmix⟩ := multiStepKernel2D_mixing_decay v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  let e : ℕ → ℝ := fun k ↦ I k - L (k % N)
  have he_bd : ∀ k : ℕ, |e k| ≤ C * (2 * M) * Real.exp (-ρ * k) := fun k ↦ by
    let ψ : UnitAddTorus (Fin 2) → ℝ := fun y ↦
      Φ (((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle), y) - L (k % N)
    have hψ_cont : Continuous ψ :=
      (hΦ.comp (continuous_const.prodMk continuous_id)).sub continuous_const
    have hψ_bd : ∀ y, |ψ y| ≤ 2 * M := fun y ↦
      (abs_sub _ _).trans (by
        linarith [hΦ_bd (((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle), y),
          hL_bd (k % N)])
    have hψ_int : (∫ y, ψ y ∂volume) = 0 := by
      have hi : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          Φ (((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle), y)) volume :=
        (hΦ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      dsimp only [ψ]
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
      exact sub_self _
    have hdec := hmix (mul_nonneg zero_le_two hM_nn) hψ_cont.measurable hψ_bd hψ_int 0 k x₀_tor
    change |∫ y : UnitAddTorus (Fin 2), ψ y ∂(multiStepKernel2D v σ dt 0 k x₀_tor)| ≤
        C * (2 * M) * Real.exp (-ρ * k) at hdec
    have hμ_int : Integrable (fun y : UnitAddTorus (Fin 2) ↦
        Φ (((((k % N : ℕ) : ℝ) * dt + offset : ℝ) : UnitAddCircle), y))
        (multiStepKernel2D v σ dt 0 k x₀_tor) :=
      (hΦ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have heq_int : (∫ y, ψ y ∂(multiStepKernel2D v σ dt 0 k x₀_tor)) = e k := by
      dsimp only [ψ, e]
      rw [hI_eq k, integral_sub hμ_int (integrable_const _), integral_const, probReal_univ,
        one_smul]
    simpa only [heq_int] using hdec
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    have hexp_t : Tendsto (fun k : ℕ ↦ C * (2 * M) * Real.exp (-ρ * (k : ℝ))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (Real.exp (-ρ)) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ_pos))
      have heq_exp : (fun k : ℕ ↦ C * (2 * M) * Real.exp (-ρ * (k : ℝ))) =
          fun k : ℕ ↦ C * (2 * M) * (Real.exp (-ρ)) ^ k :=
        funext fun k ↦ by rw [← Real.exp_nat_mul, mul_comm (-ρ) (k : ℝ)]
      rw [heq_exp]
      simpa only [mul_zero] using (tendsto_const_nhds (x := C * (2 * M))).mul hpow
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero, Real.norm_eq_abs] using he_bd k) hexp_t
  have he_cesaro := he_tendsto.cesaro
  have hL_cesaro := tendsto_periodic_cesaro hN L
  have hsum_eq : (fun n : ℕ ↦ (∑ k ∈ Finset.range n, I k) / (n : ℝ)) =
      fun n ↦ (∑ k ∈ Finset.range n, L (k % N)) / (n : ℝ) +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, e k := funext fun n ↦ by
    have hIs : ∀ k : ℕ, I k = L (k % N) + e k := fun k ↦ by dsimp only [e]; ring
    simp_rw [hIs, Finset.sum_add_distrib, div_eq_inv_mul]
    ring
  change Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, I k) / (n : ℝ)) atTop
    (𝓝 ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N, L r))
  rw [hsum_eq]
  simpa only [add_zero] using hL_cesaro.add he_cesaro

/-- First-order Riemann quadrature bound on `SpaceTimeTorus 2`: for any smooth `Φ` with
`‖D¹ (liftFun2 Φ)‖ ≤ B`, the `N`-slice Riemann sum differs from `∫ p, Φ p` by at most `B / N`. -/
theorem abs_riemann_sum_spaceTime_sub_integral_le {Φ : SpaceTimeTorus 2 → ℝ}
    (hΦ : IsSmoothSpaceTime 2 Φ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ q : STVec, ‖iteratedFDeriv ℝ 1 (liftFun2 Φ) q‖ ≤ B) {N : ℕ} (hN : 0 < N) :
    |(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        ∫ y : UnitAddTorus (Fin 2), Φ ((((r : ℝ) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y) ∂volume -
      ∫ p : SpaceTimeTorus 2, Φ p ∂volume| ≤ B / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let G : ℝ → ℝ := fun t ↦ ∫ y : UnitAddTorus (Fin 2), Φ ((t : UnitAddCircle), y) ∂volume
  have hG_cont : Continuous G := by
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuous.continuousOn
    let M : ℝ := max M₀ 0
    refine continuous_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · intro t
      exact (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro t
      exact Eventually.of_forall fun y ↦ (hM₀ _ (mem_univ _)).trans (le_max_left _ _)
    · exact Eventually.of_forall fun y ↦
        hΦ.continuous.comp ((AddCircle.continuous_mk' 1).prodMk continuous_const)
  have hint_st : (∫ p : SpaceTimeTorus 2, Φ p ∂volume) = ∫ t in (0 : ℝ)..1, G t := by
    have hfub : Integrable Φ (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrable_of_cont_st hΦ.continuous
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod Φ hfub,
      ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  let a : ℕ → ℝ := fun r ↦ (r : ℝ) / (N : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, div_self hNpos.ne']
  have hsplit : (∫ t in (0 : ℝ)..1, G t) =
      ∑ r ∈ Finset.range N, ∫ t in a r..a (r + 1), G t := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun r _ ↦ hG_cont.intervalIntegrable _ _)).symm
  have hriem : (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        ∫ y : UnitAddTorus (Fin 2), Φ ((((r : ℝ) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y) ∂volume =
      ∑ r ∈ Finset.range N, ∫ _t in a r..a (r + 1), G (a r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : a (r + 1) - a r = 1 / (N : ℝ) := by
      dsimp only [a]; push_cast; ring
    have har : (r : ℝ) * (1 / (N : ℝ)) = a r := by dsimp only [a]; ring
    rw [hlen, har]
  have hG_lip : ∀ r t : ℝ, |G r - G t| ≤ B * |r - t| := fun r t ↦ by
    have hfdiff : ∀ q : STVec, DifferentiableAt ℝ (liftFun2 Φ) q := fun q ↦
      (contDiff_liftFun2 hΦ).differentiable (by decide) q
    have hfb : ∀ q : STVec, ‖fderiv ℝ (liftFun2 Φ) q‖ ≤ B := fun q ↦ by
      simpa only [norm_iteratedFDeriv_one] using hB q
    have hpt : ∀ y : UnitAddTorus (Fin 2),
        |Φ ((r : UnitAddCircle), y) - Φ ((t : UnitAddCircle), y)| ≤ B * |r - t| := fun y ↦ by
      choose y₀ hy₀ using fun i : Fin 2 ↦ QuotientAddGroup.mk_surjective (y i)
      have hy_coe : (fun i : Fin 2 ↦ (y₀ i : UnitAddCircle)) = y := funext hy₀
      have hq1 : liftFun2 Φ (r, y₀) = Φ ((r : UnitAddCircle), y) := by
        rw [liftFun2_apply, spaceTimeLift_apply, hy_coe]
      have hq2 : liftFun2 Φ (t, y₀) = Φ ((t : UnitAddCircle), y) := by
        rw [liftFun2_apply, spaceTimeLift_apply, hy_coe]
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun q _ ↦ hfdiff q) (fun q _ ↦ hfb q) convex_univ (mem_univ (t, y₀)) (mem_univ (r, y₀))
      have hnorm_q : ‖((r, y₀) : STVec) - (t, y₀)‖ = |r - t| := by
        have hdiff : ((r, y₀) : STVec) - (t, y₀) = (r - t, 0) := by ext <;> simp
        rw [hdiff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
      rwa [hq1, hq2, hnorm_q, Real.norm_eq_abs] at hmvt
    have hir : Integrable (fun y : UnitAddTorus (Fin 2) ↦ Φ ((r : UnitAddCircle), y)) volume :=
      (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hit : Integrable (fun y : UnitAddTorus (Fin 2) ↦ Φ ((t : UnitAddCircle), y)) volume :=
      (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    dsimp only [G]
    rw [← integral_sub hir hit]
    have hnorm :
        ‖∫ y : UnitAddTorus (Fin 2),
          (Φ ((r : UnitAddCircle), y) - Φ ((t : UnitAddCircle), y)) ∂volume‖ ≤
          (B * |r - t|) * (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hpt y)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
  have hpiece : ∀ r ∈ Finset.range N,
      |(∫ _t in a r..a (r + 1), G (a r)) - ∫ t in a r..a (r + 1), G t| ≤
        B / (N : ℝ) ^ 2 := fun r _ ↦ by
    have hale : a r ≤ a (r + 1) := by dsimp only [a]; gcongr; exact Nat.le_succ r
    rw [← intervalIntegral.integral_sub (intervalIntegrable_const)
      (hG_cont.intervalIntegrable _ _)]
    have hbd : ∀ t ∈ uIoc (a r) (a (r + 1)), ‖G (a r) - G t‖ ≤ B / (N : ℝ) := fun t ht ↦ by
      rw [uIoc_of_le hale] at ht
      have hrt : |a r - t| ≤ 1 / (N : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        have : a (r + 1) - a r = 1 / (N : ℝ) := by dsimp only [a]; push_cast; ring
        linarith [ht.2]
      rw [Real.norm_eq_abs]
      exact (hG_lip (a r) t).trans
        ((mul_le_mul_of_nonneg_left hrt hB_nn).trans_eq (by ring))
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |a (r + 1) - a r| = 1 / (N : ℝ) := by
      have : a (r + 1) - a r = 1 / (N : ℝ) := by dsimp only [a]; push_cast; ring
      rw [this, abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, hlen] at hint_le
    refine hint_le.trans_eq ?_
    ring
  rw [hint_st, hsplit, hriem, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ Finset.range N, |(∫ _t in a r..a (r + 1), G (a r)) - ∫ t in a r..a (r + 1), G t|
      ≤ ∑ _r ∈ Finset.range N, B / (N : ℝ) ^ 2 := Finset.sum_le_sum hpiece
    _ = (N : ℝ) * (B / (N : ℝ) ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = B / (N : ℝ) := by field_simp [hNpos.ne']

end CesaroAndQuadrature

/-! ### 2. Theorem 4.8 (`thm:convergence`) and Remarks 4.3–4.4 (lines 738–745) -/

section Theorem4_4

private lemma abs_driftAtStep_shift_half_le (v : VelocityField 2) (c : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |driftAtStep v (1 / (N : ℝ)) c (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) -
          driftAtStep v (1 / (N : ℝ)) c p| ≤ B / (N : ℝ) := by
  have hB_unif : ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ}, 0 < N → ∀ q : STVec,
      ‖fderiv ℝ (liftFun2 (driftAtStep v (1 / (N : ℝ)) c)) q‖ ≤ B := by
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · obtain ⟨B, hB_nn, hB⟩ := exists_norm_iteratedFDeriv_liftFun2_le (v.smooth 0) 1
      exact ⟨B, hB_nn, fun _ q ↦ by
        simpa only [driftAtStep_zero, norm_iteratedFDeriv_one] using hB q⟩
    · obtain ⟨B, hB_nn, hB⟩ := exists_norm_iteratedFDeriv_shiftedVel2_le v 1
      refine ⟨B, hB_nn, fun {N} hN q ↦ ?_⟩
      have hdt : (1 / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)⟩
      simpa only [driftAtStep_one, norm_iteratedFDeriv_one] using hB _ hdt q
  obtain ⟨B, hB_nn, hB⟩ := hB_unif
  refine ⟨B / 2, div_nonneg hB_nn zero_le_two, fun {N} hN p ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let g := driftAtStep v (1 / (N : ℝ)) c
  have hg_cd : ContDiff ℝ ∞ (liftFun2 g) := contDiff_liftFun2 (driftAtStep_smooth v _ c)
  obtain ⟨τ₀, hτ₀⟩ := QuotientAddGroup.mk_surjective p.1
  choose y₀ hy₀ using fun i : Fin 2 ↦ QuotientAddGroup.mk_surjective (p.2 i)
  have hy_coe : (fun i : Fin 2 ↦ (y₀ i : UnitAddCircle)) = p.2 := funext hy₀
  have hq1 : liftFun2 g (τ₀, y₀) = g p := by
    rw [liftFun2_apply, spaceTimeLift_apply, hτ₀, hy_coe]
  have hq2 : liftFun2 g (τ₀ + 1 / (2 * (N : ℝ)), y₀) =
      g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) := by
    rw [liftFun2_apply, spaceTimeLift_apply, QuotientAddGroup.mk_add, hτ₀, hy_coe]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ ↦ hg_cd.differentiable (by decide) q) (fun q _ ↦ hB hN q) convex_univ
    (mem_univ (τ₀, y₀)) (mem_univ (τ₀ + 1 / (2 * (N : ℝ)), y₀))
  have hnorm_q : ‖((τ₀ + 1 / (2 * (N : ℝ)), y₀) : STVec) - (τ₀, y₀)‖ =
      1 / (2 * (N : ℝ)) := by
    have hd : ((τ₀ + 1 / (2 * (N : ℝ)), y₀) : STVec) - (τ₀, y₀) =
        (1 / (2 * (N : ℝ)), 0) := by ext <;> simp
    rw [hd, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      Real.norm_of_nonneg (by positivity)]
  rw [hq1, hq2, hnorm_q, Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  ring

private lemma abs_driftAtStep_sub_vel_le (v : VelocityField 2) (c : Fin 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |driftAtStep v (1 / (N : ℝ)) c p - v.val c p| ≤ D / (N : ℝ) := by
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · refine ⟨0, le_rfl, fun {N} _ p ↦ ?_⟩
    simp [driftAtStep_zero]
  · let D : ℝ := supNorm (partialSpace 0 (v.val 1)) * supNorm (v.val 0)
    have hD_nn : 0 ≤ D := mul_nonneg (supNorm_nonneg _) (supNorm_nonneg _)
    refine ⟨D, hD_nn, fun {N} hN p ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hbd := abs_shiftedVel2_sub_le v (1 / (N : ℝ)) p
    rw [abs_of_pos (one_div_pos.mpr hNpos)] at hbd
    simpa only [driftAtStep_one, D, one_div, inv_mul_eq_div] using hbd.trans_eq (by ring)

private lemma tendsto_const_div_sqrt_atTop (K : ℝ) :
    Tendsto (fun n : ℕ ↦ K / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have habs : Tendsto (fun n : ℕ ↦ |K| / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((|K| / ε) ^ 2)
    refine ⟨max M 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M 1) hn))
    have hsq_lt : (|K| / ε) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left M 1) hn)
    have hsqrt_gt : |K| / ε < Real.sqrt (n : ℝ) := by
      have hpos_s : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      nlinarith [Real.mul_self_sqrt hn_pos.le, div_nonneg (abs_nonneg K) hε.le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg K) (Real.sqrt_nonneg _)),
      div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    calc |K| = (|K| / ε) * ε := by field_simp [hε.ne']
      _ < Real.sqrt (n : ℝ) * ε := mul_lt_mul_of_pos_right hsqrt_gt hε
      _ = ε * Real.sqrt (n : ℝ) := mul_comm _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) habs
  rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Componentwise **Theorem 4.8 (`thm:convergence`, line 675)**: for every `c : Fin 2`, there is a
constant `C ≥ 0` (independent of `N`, `n`, and `x₀`) such that for every `N ≥ 1`, the limiting
diffusivity `L = lim_{n → ∞} 𝔼[(X^n_c)²] / (n Δt)` exists, is independent of `x₀`, and satisfies
`|L - (σ² + 2 ∫ χ_c v_c)| ≤ C / N`. -/
theorem effectiveDiffusivity_component_convergence (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∃ L : ℝ,
        (∀ x₀ : Fin 2 → ℝ, Tendsto
          (fun n : ℕ ↦ (∫ ξ, (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n c) ^ 2
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) /
              ((n : ℝ) * (1 / (N : ℝ))))
          atTop (𝓝 L)) ∧
        |L - (σ ^ 2 + 2 * ∫ p : SpaceTimeTorus 2,
          continuousCellCorrector v.toGeneralVelocityField σ hσ c p * v.val c p)| ≤
          C / (N : ℝ) := by
  let Mg : ℝ := supNorm (v.val c)
  have hMg_nn : 0 ≤ Mg := supNorm_nonneg _
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  have hχ_sm : IsSmoothSpaceTime 2 χ := continuousCellCorrector_smooth _ σ hσ c
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hχ_sm.exists_abs_le
  obtain ⟨C_ito, hC_ito_nn, hC_ito⟩ := ito_taylor_cross_term_le v hσ c
  have hC_cell_exists : ∃ C_cell : ℝ, 0 ≤ C_cell ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |χ p - discreteCell2D v σ N (driftAtStep v (1 / (N : ℝ)) c) p| ≤ C_cell / (N : ℝ) := by
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · obtain ⟨C₀, hC₀_nn, hC₀⟩ := supNorm_discreteCell1_sub_le v hσ
      refine ⟨C₀, hC₀_nn, fun {N} hN p ↦ ?_⟩
      have hcont : Continuous fun q : SpaceTimeTorus 2 ↦
          continuousCellCorrector v.toGeneralVelocityField σ hσ 0 q - discreteCell1 v σ N q :=
        hχ_sm.continuous.sub
          (discreteCell1_def v σ N ▸
            (discreteCell2D_lemma v hσ hN (v.smooth 0) (v.meanZero 0)).1.continuous)
      have hle := (abs_le_supNorm_of_continuous hcont p).trans (hC₀ hN)
      simpa only [χ, driftAtStep_zero, discreteCell1_def] using hle
    · obtain ⟨C₁, hC₁_nn, hC₁⟩ := supNorm_discreteCell2D_shiftedVel2_sub_le v hσ
      refine ⟨C₁, hC₁_nn, fun {N} hN p ↦ ?_⟩
      have hcont : Continuous fun q : SpaceTimeTorus 2 ↦
          continuousCellCorrector v.toGeneralVelocityField σ hσ 1 q -
            discreteCell2D v σ N (shiftedVel2 v (1 / (N : ℝ))) q :=
        hχ_sm.continuous.sub
          (discreteCell2D_lemma v hσ hN (isSmoothSpaceTime_shiftedVel2 v _)
            (shiftedVel2_meanZero v _)).1.continuous
      have hle := (abs_le_supNorm_of_continuous hcont p).trans (hC₁ hN)
      simpa only [χ, driftAtStep_one] using hle
  obtain ⟨C_cell, hC_cell_nn, hC_cell⟩ := hC_cell_exists
  obtain ⟨B_shift, hB_shift_nn, hB_shift⟩ := abs_driftAtStep_shift_half_le v c
  obtain ⟨D_vel, hD_vel_nn, hD_vel⟩ := abs_driftAtStep_sub_vel_le v c
  let Φ₀ : SpaceTimeTorus 2 → ℝ := fun p ↦ χ p * v.val c p
  have hΦ₀_sm : IsSmoothSpaceTime 2 Φ₀ := isSmoothSpaceTime_mul hχ_sm (v.smooth c)
  obtain ⟨B_quad, hB_quad_nn, hB_quad⟩ := exists_norm_iteratedFDeriv_liftFun2_le hΦ₀_sm 1
  let C : ℝ := Mg ^ 2 + 2 * (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel + B_quad)
  refine ⟨C, by positivity, fun {N} hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let dt : ℝ := 1 / (N : ℝ)
  let g := driftAtStep v dt c
  let w := discreteCell2D v σ N g
  have hg_sm := driftAtStep_smooth v dt c
  have hg_mean := driftAtStep_meanZero v dt c
  have hw_lemma := discreteCell2D_lemma v hσ hN hg_sm hg_mean
  have hw_sm := hw_lemma.1
  let G_avg : ℝ := dt * ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
    ∫ y : UnitAddTorus (Fin 2),
      (g ((((r : ℝ) * dt + 1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), y)) ^ 2 ∂volume)
  let K_avg : ℝ := (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
    ∫ y : UnitAddTorus (Fin 2),
      crossTermIntegrand v σ N c g w ((((r : ℝ) * dt : ℝ) : UnitAddCircle), y) ∂volume
  let L : ℝ := σ ^ 2 + G_avg + 2 * K_avg
  refine ⟨L, fun x₀ ↦ ?_, ?_⟩
  · obtain ⟨Bw, hBw_nn, hBw⟩ := hw_sm.exists_abs_le
    obtain ⟨C43, hC43_nn, hC43⟩ := theorem_4_3_comp v hσ x₀ c
    have hTerm1 : Tendsto (fun n : ℕ ↦ (x₀ c) ^ 2 / ((n : ℝ) * dt)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (x₀ c) ^ 2 / ((n : ℝ) * dt)) =
          fun n : ℕ ↦ ((x₀ c) ^ 2 * (N : ℝ)) / (n : ℝ) := funext fun n ↦ by
        dsimp only [dt]; field_simp
      rw [heq]
      exact tendsto_const_div_atTop_nhds_zero_nat _
    have hTerm3 : Tendsto (fun n : ℕ ↦
        (dt ^ 2 * ∑ k ∈ Finset.range n,
          ∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
            (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) / ((n : ℝ) * dt))
        atTop (𝓝 G_avg) := by
      have hces := tendsto_cesaro_periodic v hσ hN (1 / (2 * (N : ℝ))) x₀
        (Φ := fun p ↦ (g p) ^ 2) (hg_sm.continuous.pow 2)
      have heq : (fun n : ℕ ↦
          (dt ^ 2 * ∑ k ∈ Finset.range n,
            ∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
              (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) / ((n : ℝ) * dt)) =
          fun n ↦ dt * ((∑ k ∈ Finset.range n,
            ∫ ξ, (g (spaceTimeLift ((k : ℝ) * dt + 1 / (2 * (N : ℝ)))
              (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) / (n : ℝ)) := funext fun n ↦ by
        have hdt_ne : dt ≠ 0 := by dsimp only [dt]; positivity
        have harg : ∀ k : ℕ, ((k : ℝ) + 1 / 2) * dt = (k : ℝ) * dt + 1 / (2 * (N : ℝ)) :=
          fun k ↦ by dsimp only [dt]; ring
        have hrw (a : ℝ) : (dt ^ 2 * a) / ((n : ℝ) * dt) = dt * (a / (n : ℝ)) := by
          field_simp [hdt_ne]
        simp_rw [harg]
        exact hrw _
      rw [heq]
      exact tendsto_const_nhds.mul hces
    have hTerm4 : Tendsto (fun n : ℕ ↦
        (2 * (w (spaceTimeLift 0 x₀) * x₀ c -
          ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
            schemePath2D v σ dt ξ x₀ n c ∂probP2D)) / ((n : ℝ) * dt))
        atTop (𝓝 0) := by
      let C_bdy : ℝ := 2 * (N : ℝ) * Bw * |x₀ c| + (N : ℝ) * Bw * (1 + C43)
      have hbd_n : ∀ n : ℕ, 1 ≤ n →
          |(2 * (w (spaceTimeLift 0 x₀) * x₀ c -
            ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
              schemePath2D v σ dt ξ x₀ n c ∂probP2D)) / ((n : ℝ) * dt)| ≤
            C_bdy / Real.sqrt (n : ℝ) := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hX2_int : Integrable (fun ξ ↦ (schemePath2D v σ dt ξ x₀ n c) ^ 2) probP2D := by
          simp_rw [schemePath2D_def]; exact integrable_sq_schemePath2DFrom v σ dt 0 x₀ n c
        have hbd_int : Integrable (fun ξ ↦
            w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
              schemePath2D v σ dt ξ x₀ n c) probP2D := by
          have heq : (fun ξ ↦ w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
              schemePath2D v σ dt ξ x₀ n c) =
              fun ξ ↦ schemePath2DFrom v σ dt 0 ξ x₀ n c *
                w (spaceTimeLift ((n : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ n)) :=
            funext fun _ ↦ by rw [schemePath2D_def, mul_comm]
          have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
              w (spaceTimeLift ((n : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ n))) :=
            hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
              (measurable_schemePath2DFrom v σ dt 0 x₀ n)))
          rw [heq]
          exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ n c hm.aestronglyMeasurable
            fun _ ↦ hBw _
        have hdom_int : Integrable (fun ξ ↦
            (Bw * Real.sqrt (n : ℝ) / 2) *
              (1 + (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ))) probP2D :=
          ((integrable_const _).add (hX2_int.div_const _)).const_mul _
        have hint_le : |∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
            schemePath2D v σ dt ξ x₀ n c ∂probP2D| ≤
            (Bw * Real.sqrt (n : ℝ) / 2) * (1 + C43) := by
          have h1 := abs_integral_le_integral_abs (μ := probP2D) (f := fun ξ ↦
            w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
              schemePath2D v σ dt ξ x₀ n c)
          have h2 : (∫ ξ, |w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
              schemePath2D v σ dt ξ x₀ n c| ∂probP2D) ≤
              ∫ ξ, (Bw * Real.sqrt (n : ℝ) / 2) *
                (1 + (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ)) ∂probP2D := by
            refine integral_mono hbd_int.abs hdom_int fun ξ ↦ ?_
            rw [abs_mul]
            have hbw :
                |w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n))| *
                    |schemePath2D v σ dt ξ x₀ n c| ≤
                  Bw * |schemePath2D v σ dt ξ x₀ n c| :=
              mul_le_mul_of_nonneg_right
                (hBw (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)))
                (abs_nonneg _)
            have ham : 2 * (|schemePath2D v σ dt ξ x₀ n c| / Real.sqrt (n : ℝ)) ≤
                1 + (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ) := by
              have hsq := sq_nonneg (1 - |schemePath2D v σ dt ξ x₀ n c| / Real.sqrt (n : ℝ))
              have hden : (|schemePath2D v σ dt ξ x₀ n c| / Real.sqrt (n : ℝ)) ^ 2 =
                  (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ) := by
                rw [div_pow, sq_abs, Real.sq_sqrt hn_pos.le]
              linarith
            have hscale : |schemePath2D v σ dt ξ x₀ n c| ≤
                (Real.sqrt (n : ℝ) / 2) * (1 + (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_left ham (by positivity : 0 ≤ Real.sqrt (n : ℝ) / 2)
              have hlhs : (Real.sqrt (n : ℝ) / 2) *
                  (2 * (|schemePath2D v σ dt ξ x₀ n c| / Real.sqrt (n : ℝ))) =
                  |schemePath2D v σ dt ξ x₀ n c| := by
                field_simp [hsqrt_pos.ne']
              linarith
            calc |w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n))| *
                  |schemePath2D v σ dt ξ x₀ n c|
                ≤ Bw * |schemePath2D v σ dt ξ x₀ n c| := hbw
              _ ≤ Bw * ((Real.sqrt (n : ℝ) / 2) *
                    (1 + (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hscale hBw_nn
              _ = _ := by ring
          have h3 : (∫ ξ, (Bw * Real.sqrt (n : ℝ) / 2) *
              (1 + (schemePath2D v σ dt ξ x₀ n c) ^ 2 / (n : ℝ)) ∂probP2D) =
              (Bw * Real.sqrt (n : ℝ) / 2) *
                (1 + (∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D) / (n : ℝ)) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hX2_int.div_const _),
              integral_const, probReal_univ, one_smul, integral_div]
          have h4 := hC43 hN hn
          calc |∫ ξ, _ ∂probP2D| ≤ _ := h1.trans h2
            _ = _ := h3
            _ ≤ (Bw * Real.sqrt (n : ℝ) / 2) * (1 + C43) := by gcongr
        have h0_le : |w (spaceTimeLift 0 x₀) * x₀ c| ≤ Bw * |x₀ c| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hBw _) (abs_nonneg _)
        have hnsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact Real.one_le_sqrt.mpr this
        have hnum_le : |2 * (w (spaceTimeLift 0 x₀) * x₀ c -
            ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
              schemePath2D v σ dt ξ x₀ n c ∂probP2D)| ≤
            (2 * Bw * |x₀ c| + Bw * (1 + C43)) * Real.sqrt (n : ℝ) := by
          rw [abs_mul, abs_of_nonneg zero_le_two]
          calc 2 * |w (spaceTimeLift 0 x₀) * x₀ c - ∫ ξ, _ ∂probP2D|
              ≤ 2 * (|w (spaceTimeLift 0 x₀) * x₀ c| + |∫ ξ, _ ∂probP2D|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two
            _ ≤ 2 * (Bw * |x₀ c| + (Bw * Real.sqrt (n : ℝ) / 2) * (1 + C43)) := by gcongr
            _ = 2 * Bw * |x₀ c| * 1 + Bw * (1 + C43) * Real.sqrt (n : ℝ) := by ring
            _ ≤ 2 * Bw * |x₀ c| * Real.sqrt (n : ℝ) + Bw * (1 + C43) * Real.sqrt (n : ℝ) := by
                gcongr
            _ = (2 * Bw * |x₀ c| + Bw * (1 + C43)) * Real.sqrt (n : ℝ) := by ring
        rw [abs_div, abs_of_pos (mul_pos hn_pos (by dsimp only [dt]; positivity))]
        calc _ ≤ ((2 * Bw * |x₀ c| + Bw * (1 + C43)) * Real.sqrt (n : ℝ)) / ((n : ℝ) * dt) :=
              div_le_div_of_nonneg_right hnum_le (by dsimp only [dt]; positivity)
          _ = C_bdy / Real.sqrt (n : ℝ) := by
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              dsimp only [C_bdy, dt]
              field_simp [hsqrt_pos.ne', hn_pos.ne']
              rw [hsq]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ by
          simpa only [sub_zero, Real.norm_eq_abs] using hbd_n n hn)
        (tendsto_const_div_sqrt_atTop C_bdy)
    have hTerm5 : Tendsto (fun n : ℕ ↦
        (2 * ∑ k ∈ Finset.range n,
          ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D) /
          ((n : ℝ) * dt))
        atTop (𝓝 (2 * K_avg)) := by
      have hces := tendsto_cesaro_periodic v hσ hN 0 x₀
        (Φ := crossTermIntegrand v σ N c g w)
        (continuous_crossTermIntegrand v σ N c hg_sm.continuous hw_sm.continuous)
      have heq : (fun n : ℕ ↦
          (2 * ∑ k ∈ Finset.range n,
            ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
              (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D) /
            ((n : ℝ) * dt)) =
          fun n ↦ 2 * ((∑ k ∈ Finset.range n,
            ∫ ξ, crossTermIntegrand v σ N c g w (spaceTimeLift ((k : ℝ) * dt + 0)
              (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) / (n : ℝ)) := funext fun n ↦ by
        have hcross : ∀ k : ℕ,
            (N : ℝ) * ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
                (schemePath2D v σ dt ξ x₀ (k + 1))) *
                (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D =
              ∫ ξ, crossTermIntegrand v σ N c g w (spaceTimeLift ((k : ℝ) * dt + 0)
                (schemePath2D v σ dt ξ x₀ k)) ∂probP2D := fun k ↦ by
          rw [add_zero]
          exact integral_schemePath2D_cross_eq v σ N x₀ c hw_sm k
        have hdt_ne : dt ≠ 0 := by dsimp only [dt]; positivity
        have hrw (a : ℝ) : (2 * a) / ((n : ℝ) * dt) = 2 * (((N : ℝ) * a) / (n : ℝ)) := by
          dsimp only [dt]; field_simp [hdt_ne]
        calc (2 * ∑ k ∈ Finset.range n,
              ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
                  (schemePath2D v σ dt ξ x₀ (k + 1))) *
                (schemePath2D v σ dt ξ x₀ (k + 1) c -
                  schemePath2D v σ dt ξ x₀ k c) ∂probP2D) / ((n : ℝ) * dt)
            = 2 * (((N : ℝ) * ∑ k ∈ Finset.range n,
                  ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
                      (schemePath2D v σ dt ξ x₀ (k + 1))) *
                    (schemePath2D v σ dt ξ x₀ (k + 1) c -
                      schemePath2D v σ dt ξ x₀ k c) ∂probP2D) / (n : ℝ)) := hrw _
          _ = 2 * ((∑ k ∈ Finset.range n, (N : ℝ) *
                  ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
                      (schemePath2D v σ dt ξ x₀ (k + 1))) *
                    (schemePath2D v σ dt ξ x₀ (k + 1) c -
                      schemePath2D v σ dt ξ x₀ k c) ∂probP2D) / (n : ℝ)) := by
                rw [Finset.mul_sum]
          _ = 2 * ((∑ k ∈ Finset.range n,
                ∫ ξ, crossTermIntegrand v σ N c g w (spaceTimeLift ((k : ℝ) * dt + 0)
                  (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) / (n : ℝ)) := by
                simp_rw [hcross]
      have hces' :
          Tendsto
            (fun n : ℕ ↦
              (∑ k ∈ Finset.range n,
                ∫ ξ, crossTermIntegrand v σ N c g w (spaceTimeLift ((k : ℝ) * dt + 0)
                  (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) / (n : ℝ))
            atTop (𝓝 K_avg) := by
        simpa only [add_zero] using hces
      rw [heq]
      exact (tendsto_const_nhds (x := (2 : ℝ))).mul hces'
    have hsplit_n : ∀ n : ℕ, 1 ≤ n →
        (∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D) / ((n : ℝ) * dt) =
          (x₀ c) ^ 2 / ((n : ℝ) * dt) + σ ^ 2 +
            (dt ^ 2 * ∑ k ∈ Finset.range n,
              ∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
                (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) / ((n : ℝ) * dt) +
            (2 * (w (spaceTimeLift 0 x₀) * x₀ c -
              ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
                schemePath2D v σ dt ξ x₀ n c ∂probP2D)) / ((n : ℝ) * dt) +
            (2 * ∑ k ∈ Finset.range n,
              ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
                  (schemePath2D v σ dt ξ x₀ (k + 1))) *
                (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D) /
              ((n : ℝ) * dt) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdt_ne : dt ≠ 0 := by dsimp only [dt]; positivity
      have hdecomp := integral_sq_schemePath2D_eq v hσ hN x₀ c n
      change (∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D) =
          (x₀ c) ^ 2 + (n : ℝ) * dt * σ ^ 2 +
            (dt ^ 2 * ∑ k ∈ Finset.range n,
              ∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
                (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) +
            2 * (w (spaceTimeLift 0 x₀) * x₀ c -
              ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
                schemePath2D v σ dt ξ x₀ n c ∂probP2D) +
            2 * ∑ k ∈ Finset.range n,
              ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
                  (schemePath2D v σ dt ξ x₀ (k + 1))) *
                (schemePath2D v σ dt ξ x₀ (k + 1) c -
                  schemePath2D v σ dt ξ x₀ k c) ∂probP2D at hdecomp
      have hrw (a b d e : ℝ) :
          (a + (n : ℝ) * dt * σ ^ 2 + b + d + e) / ((n : ℝ) * dt) =
            a / ((n : ℝ) * dt) + σ ^ 2 + b / ((n : ℝ) * dt) + d / ((n : ℝ) * dt) +
              e / ((n : ℝ) * dt) := by
        field_simp [hn_pos.ne', hdt_ne]
      rw [hdecomp]
      exact hrw _ _ _ _
    have hlim :=
      (((hTerm1.add (tendsto_const_nhds (x := σ ^ 2))).add hTerm3).add hTerm4).add hTerm5
    have hlim_eq : 0 + σ ^ 2 + G_avg + 0 + 2 * K_avg = L := by dsimp only [L]; ring
    rw [hlim_eq] at hlim
    exact hlim.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ (hsplit_n n hn).symm)
  · have hG_avg_bd : |G_avg| ≤ Mg ^ 2 / (N : ℝ) := by
      have hterm : ∀ r ∈ Finset.range N,
          |∫ y : UnitAddTorus (Fin 2),
            (g ((((r : ℝ) * dt + 1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), y)) ^ 2 ∂volume| ≤
            Mg ^ 2 := fun r _ ↦ by
        have hnorm :
            ‖∫ y : UnitAddTorus (Fin 2),
              (g ((((r : ℝ) * dt + 1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), y)) ^ 2 ∂volume‖ ≤
              Mg ^ 2 * (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_driftAtStep_le v dt c _) 2)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
      have hsum : |(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          ∫ y : UnitAddTorus (Fin 2),
            (g ((((r : ℝ) * dt + 1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), y)) ^ 2 ∂volume| ≤
          Mg ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
        calc (1 / (N : ℝ)) * |∑ r ∈ Finset.range N, _|
            ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, |∫ y, _ ∂volume| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (N : ℝ)) * ∑ _r ∈ Finset.range N, Mg ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = (1 / (N : ℝ)) * ((N : ℝ) * Mg ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = Mg ^ 2 := by field_simp [hNpos.ne']
      dsimp only [G_avg]
      rw [abs_mul, abs_of_nonneg (by dsimp only [dt]; positivity)]
      exact (mul_le_mul_of_nonneg_left hsum (by dsimp only [dt]; positivity)).trans_eq
        (by dsimp only [dt]; ring)
    have hslice_bd : ∀ r ∈ Finset.range N,
        |∫ y : UnitAddTorus (Fin 2),
            crossTermIntegrand v σ N c g w ((((r : ℝ) * dt : ℝ) : UnitAddCircle), y) ∂volume -
          ∫ y : UnitAddTorus (Fin 2), Φ₀ ((((r : ℝ) * dt : ℝ) : UnitAddCircle), y) ∂volume| ≤
          (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) := fun r _ ↦ by
      let τr : UnitAddCircle := (((r : ℝ) * dt : ℝ) : UnitAddCircle)
      have hpt : ∀ y : UnitAddTorus (Fin 2),
          |crossTermIntegrand v σ N c g w (τr, y) - Φ₀ (τr, y) -
              σ ^ 2 * partialSpace c w (τr, y)| ≤
            (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) := fun y ↦ by
        let p : SpaceTimeTorus 2 := (τr, y)
        let p_mid : SpaceTimeTorus 2 := (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2)
        have h1 := hC_ito hN p
        change |crossTermIntegrand v σ N c g w p -
            (w p * g p_mid + σ ^ 2 * partialSpace c w p)| ≤ C_ito / (N : ℝ) at h1
        have h2 : |w p * g p_mid - χ p * g p_mid| ≤ (C_cell * Mg) / (N : ℝ) := by
          have : w p * g p_mid - χ p * g p_mid = -(χ p - w p) * g p_mid := by ring
          rw [this, abs_mul, abs_neg]
          refine (mul_le_mul (hC_cell hN p) (abs_driftAtStep_le v dt c p_mid)
            (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h3 : |χ p * g p_mid - χ p * g p| ≤ (Mχ * B_shift) / (N : ℝ) := by
          have : χ p * g p_mid - χ p * g p = χ p * (g p_mid - g p) := by ring
          rw [this, abs_mul]
          refine (mul_le_mul (hMχ p) (hB_shift hN p) (abs_nonneg _) hMχ_nn).trans_eq (by ring)
        have h4 : |χ p * g p - Φ₀ p| ≤ (Mχ * D_vel) / (N : ℝ) := by
          have : χ p * g p - Φ₀ p = χ p * (g p - v.val c p) := by dsimp only [Φ₀]; ring
          rw [this, abs_mul]
          refine (mul_le_mul (hMχ p) (hD_vel hN p) (abs_nonneg _) hMχ_nn).trans_eq (by ring)
        have hsplit : crossTermIntegrand v σ N c g w p - Φ₀ p - σ ^ 2 * partialSpace c w p =
            (crossTermIntegrand v σ N c g w p - (w p * g p_mid + σ ^ 2 * partialSpace c w p)) +
              (w p * g p_mid - χ p * g p_mid) + (χ p * g p_mid - χ p * g p) +
              (χ p * g p - Φ₀ p) := by ring
        rw [hsplit]
        refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
        calc |crossTermIntegrand v σ N c g w p - (w p * g p_mid + σ ^ 2 * partialSpace c w p)| +
              |w p * g p_mid - χ p * g p_mid| + |χ p * g p_mid - χ p * g p| +
              |χ p * g p - Φ₀ p|
            ≤ C_ito / (N : ℝ) + (C_cell * Mg) / (N : ℝ) + (Mχ * B_shift) / (N : ℝ) +
                (Mχ * D_vel) / (N : ℝ) :=
              add_le_add (add_le_add (add_le_add h1 h2) h3) h4
          _ = (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) := by ring
      have hzero : (∫ y : UnitAddTorus (Fin 2), σ ^ 2 * partialSpace c w (τr, y) ∂volume) = 0 := by
        rw [integral_const_mul, integral_partialSpace_slice_eq_zero c τr hw_sm, mul_zero]
      have hic : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          crossTermIntegrand v σ N c g w (τr, y)) volume :=
        ((continuous_crossTermIntegrand v σ N c hg_sm.continuous hw_sm.continuous).comp
          (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hiΦ : Integrable (fun y : UnitAddTorus (Fin 2) ↦ Φ₀ (τr, y)) volume :=
        (hΦ₀_sm.continuous.comp
          (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hip : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          σ ^ 2 * partialSpace c w (τr, y)) volume :=
        (continuous_const.mul ((isSmoothSpaceTime_partialSpace c hw_sm).continuous.comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hid := integral_sub (hic.sub hiΦ) hip
      dsimp only [Pi.sub_apply] at hid
      rw [← integral_sub hic hiΦ, ← sub_zero (∫ y, _ - _ ∂volume), ← hzero, ← hid]
      have hnorm :
          ‖∫ y : UnitAddTorus (Fin 2),
              (crossTermIntegrand v σ N c g w (τr, y) - Φ₀ (τr, y) -
                σ ^ 2 * partialSpace c w (τr, y)) ∂volume‖ ≤
            ((C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ)) *
              (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hpt y)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
    have hK_slice : |K_avg - (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          ∫ y : UnitAddTorus (Fin 2), Φ₀ ((((r : ℝ) * dt : ℝ) : UnitAddCircle), y) ∂volume| ≤
        (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) := by
      dsimp only [K_avg]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
      calc (1 / (N : ℝ)) * |∑ r ∈ Finset.range N, _|
          ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ _r ∈ Finset.range N,
              (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice_bd) (by positivity)
        _ = (1 / (N : ℝ)) * ((N : ℝ) *
              ((C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) := by
            field_simp [hNpos.ne']
    have hK_quad := abs_riemann_sum_spaceTime_sub_integral_le hΦ₀_sm hB_quad_nn hB_quad hN
    have hK_tot : |K_avg - ∫ p : SpaceTimeTorus 2, Φ₀ p ∂volume| ≤
        (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel + B_quad) / (N : ℝ) := by
      calc |K_avg - ∫ p, Φ₀ p ∂volume|
          = |(K_avg - (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
                ∫ y, Φ₀ ((((r : ℝ) * dt : ℝ) : UnitAddCircle), y) ∂volume) +
              ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
                ∫ y, Φ₀ ((((r : ℝ) * dt : ℝ) : UnitAddCircle), y) ∂volume -
                ∫ p, Φ₀ p ∂volume)| := by rw [sub_add_sub_cancel]
        _ ≤ |_ - _| + |_ - _| := abs_add_le _ _
        _ ≤ (C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel) / (N : ℝ) + B_quad / (N : ℝ) :=
            add_le_add hK_slice hK_quad
        _ = _ := by ring
    have hL_diff : L - (σ ^ 2 + 2 * ∫ p : SpaceTimeTorus 2, Φ₀ p ∂volume) =
        G_avg + 2 * (K_avg - ∫ p : SpaceTimeTorus 2, Φ₀ p ∂volume) := by
      dsimp only [L]; ring
    rw [hL_diff]
    have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg zero_le_two
    calc |G_avg + 2 * (K_avg - ∫ p, Φ₀ p ∂volume)|
        ≤ |G_avg| + |2 * (K_avg - ∫ p, Φ₀ p ∂volume)| := abs_add_le _ _
      _ = |G_avg| + 2 * |K_avg - ∫ p, Φ₀ p ∂volume| := by
          rw [abs_mul (2 : ℝ), h2]
      _ ≤ Mg ^ 2 / (N : ℝ) +
            2 * ((C_ito + C_cell * Mg + Mχ * B_shift + Mχ * D_vel + B_quad) / (N : ℝ)) :=
          add_le_add hG_avg_bd (mul_le_mul_of_nonneg_left hK_tot zero_le_two)
      _ = C / (N : ℝ) := by dsimp only [C]; ring

/-- **Theorem 4.8 (`thm:convergence`, line 675)**: for the first component $x^n_1$ of
`schemePath2D`, there exists a constant `C ≥ 0` independent of `N`, `n`, and `x₀` such that for
every `N ≥ 1`, `lim_{n → ∞} 𝔼[(x^n_1)²] / (n Δt)` exists and lies within `C / N` of
`σ² + 2 ∫ χ_1 v_1`. -/
theorem theorem_4_4 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∃ L : ℝ,
        (∀ x₀ : Fin 2 → ℝ, Tendsto
          (fun n : ℕ ↦ (∫ ξ, (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 0) ^ 2
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) /
              ((n : ℝ) * (1 / (N : ℝ))))
          atTop (𝓝 L)) ∧
        |L - (σ ^ 2 + 2 * ∫ p : SpaceTimeTorus 2,
          continuousCellCorrector v.toGeneralVelocityField σ hσ 0 p * v.val 0 p)| ≤ C / (N : ℝ) :=
  effectiveDiffusivity_component_convergence v hσ 0

/-- Centered Lagrangian effective diffusivity form Eq. (8) of **Theorem 4.8**:
`lim_{n → ∞} 𝔼[(X^n_c - x₀ c)²] / (n Δt)` equals the same limit `L` and satisfies
`|L - (σ² + 2 ∫ χ_c v_c)| ≤ C / N`. -/
theorem theorem_4_4_centered (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (c : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∃ L : ℝ,
        (∀ x₀ : Fin 2 → ℝ, Tendsto
          (fun n : ℕ ↦ (∫ ξ, (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n c - x₀ c) ^ 2
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) /
              ((n : ℝ) * (1 / (N : ℝ))))
          atTop (𝓝 L)) ∧
        |L - (σ ^ 2 + 2 * ∫ p : SpaceTimeTorus 2,
          continuousCellCorrector v.toGeneralVelocityField σ hσ c p * v.val c p)| ≤
          C / (N : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := effectiveDiffusivity_component_convergence v hσ c
  refine ⟨C, hC_nn, fun {N} hN ↦ ?_⟩
  obtain ⟨L, hL_tend, hL_bd⟩ := hC hN
  refine ⟨L, fun x₀ ↦ ?_, hL_bd⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let dt : ℝ := 1 / (N : ℝ)
  have hmean_bd : ∃ B₁ : ℝ, ∀ n : ℕ, |∫ ξ, schemePath2D v σ dt ξ x₀ n c ∂probP2D| ≤ B₁ := by
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · obtain ⟨C₁, _, hC₁⟩ := abs_scheme_expectation_le v hσ hN
      refine ⟨|x₀ 0| + C₁ * supNorm (v.val 0), fun n ↦ ?_⟩
      simpa only [schemePath2D_def, dt, one_div] using hC₁ 0 x₀ n
    · obtain ⟨C₂, _, hC₂⟩ := abs_scheme_expectation_one_le v hσ hN
      refine ⟨|x₀ 1| + C₂ * supNorm (v.val 1), fun n ↦ ?_⟩
      simpa only [schemePath2D_def, dt, one_div] using hC₂ 0 x₀ n
  obtain ⟨B₁, hB₁⟩ := hmean_bd
  have hcorr_zero : Tendsto (fun n : ℕ ↦
      ((x₀ c) ^ 2 - 2 * x₀ c * ∫ ξ, schemePath2D v σ dt ξ x₀ n c ∂probP2D) / ((n : ℝ) * dt))
      atTop (𝓝 0) := by
    have hbd : ∀ n ≥ 1,
        |((x₀ c) ^ 2 - 2 * x₀ c * ∫ ξ, schemePath2D v σ dt ξ x₀ n c ∂probP2D) /
            ((n : ℝ) * dt)| ≤
          ((N : ℝ) * ((x₀ c) ^ 2 + 2 * |x₀ c| * B₁)) / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [abs_div, abs_of_pos (mul_pos hn_pos (by dsimp only [dt]; positivity))]
      have hnum : |(x₀ c) ^ 2 - 2 * x₀ c * ∫ ξ, schemePath2D v σ dt ξ x₀ n c ∂probP2D| ≤
          (x₀ c) ^ 2 + 2 * |x₀ c| * B₁ := by
        calc |(x₀ c) ^ 2 - 2 * x₀ c * ∫ ξ, _ ∂probP2D|
            ≤ |(x₀ c) ^ 2| + |2 * x₀ c * ∫ ξ, _ ∂probP2D| := abs_sub _ _
          _ = (x₀ c) ^ 2 + 2 * |x₀ c| * |∫ ξ, _ ∂probP2D| := by
              rw [abs_sq, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
          _ ≤ (x₀ c) ^ 2 + 2 * |x₀ c| * B₁ := by gcongr; exact hB₁ n
      calc _ ≤ ((x₀ c) ^ 2 + 2 * |x₀ c| * B₁) / ((n : ℝ) * dt) :=
            div_le_div_of_nonneg_right hnum (by dsimp only [dt]; positivity)
        _ = ((N : ℝ) * ((x₀ c) ^ 2 + 2 * |x₀ c| * B₁)) / (n : ℝ) := by
            dsimp only [dt]; field_simp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        simpa only [sub_zero, Real.norm_eq_abs] using hbd n hn)
      (tendsto_const_div_atTop_nhds_zero_nat _)
  have heq : ∀ n : ℕ,
      (∫ ξ, (schemePath2D v σ dt ξ x₀ n c - x₀ c) ^ 2 ∂probP2D) / ((n : ℝ) * dt) =
        (∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D) / ((n : ℝ) * dt) +
          ((x₀ c) ^ 2 - 2 * x₀ c * ∫ ξ, schemePath2D v σ dt ξ x₀ n c ∂probP2D) /
            ((n : ℝ) * dt) := fun n ↦ by
    have hX2 : Integrable (fun ξ ↦ (schemePath2D v σ dt ξ x₀ n c) ^ 2) probP2D := by
      simp_rw [schemePath2D_def]; exact integrable_sq_schemePath2DFrom v σ dt 0 x₀ n c
    have hX1 : Integrable (fun ξ ↦ schemePath2D v σ dt ξ x₀ n c) probP2D := by
      simp_rw [schemePath2D_def]; exact integrable_schemePath2DFrom v σ dt 0 x₀ n c
    have hsplit : (fun ξ : ℕ → Fin 2 → ℝ ↦ (schemePath2D v σ dt ξ x₀ n c - x₀ c) ^ 2) =
        fun ξ ↦ (schemePath2D v σ dt ξ x₀ n c) ^ 2 +
          ((x₀ c) ^ 2 - 2 * x₀ c * schemePath2D v σ dt ξ x₀ n c) := funext fun _ ↦ by ring
    have hsub : Integrable (fun ξ ↦ (x₀ c) ^ 2 - 2 * x₀ c * schemePath2D v σ dt ξ x₀ n c)
        probP2D :=
      (integrable_const _).sub (hX1.const_mul _)
    rw [hsplit, integral_add hX2 hsub, integral_sub (integrable_const _) (hX1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, add_div]
  have hLt : Tendsto (fun n : ℕ ↦
      (∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D) / ((n : ℝ) * dt))
      atTop (𝓝 L) := hL_tend x₀
  have heq' : (fun n : ℕ ↦
      (∫ ξ, (schemePath2D v σ dt ξ x₀ n c - x₀ c) ^ 2 ∂probP2D) / ((n : ℝ) * dt)) =
      fun n ↦ (∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D) / ((n : ℝ) * dt) +
        ((x₀ c) ^ 2 - 2 * x₀ c * ∫ ξ, schemePath2D v σ dt ξ x₀ n c ∂probP2D) /
          ((n : ℝ) * dt) := funext heq
  change Tendsto (fun n : ℕ ↦
      (∫ ξ, (schemePath2D v σ dt ξ x₀ n c - x₀ c) ^ 2 ∂probP2D) / ((n : ℝ) * dt))
      atTop (𝓝 L)
  rw [heq']
  simpa only [add_zero] using hLt.add hcorr_zero

/-- **Remark 4.3 (lines 738–742)**: dividing both sides of Theorem 4.8 (line 675) by `2` recovers
Eulerian effective diffusivity Eq. (4)
(`D^E_{11} = σ² / 2 + ∫ v_1 χ_1 = D^{E,\mathrm{sym}}_{11}`). -/
theorem remark_4_3_eulerDiffusivity_eq (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∃ L : ℝ,
        (∀ x₀ : Fin 2 → ℝ, Tendsto
          (fun n : ℕ ↦ (∫ ξ, (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 0 - x₀ 0) ^ 2
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) /
              (2 * ((n : ℝ) * (1 / (N : ℝ)))))
          atTop (𝓝 (L / 2))) ∧
        |L / 2 - eulerDiffusivity v.toGeneralVelocityField
            (continuousCellCorrector v.toGeneralVelocityField σ hσ) σ 0 0| ≤ C / (N : ℝ) ∧
        eulerDiffusivity v.toGeneralVelocityField
            (continuousCellCorrector v.toGeneralVelocityField σ hσ) σ 0 0 =
          eulerDiffusivitySym (continuousCellCorrector v.toGeneralVelocityField σ hσ) σ 0 0 := by
  obtain ⟨C, hC_nn, hC⟩ := theorem_4_4_centered v hσ 0
  refine ⟨C / 2, div_nonneg hC_nn zero_le_two, fun {N} hN ↦ ?_⟩
  obtain ⟨L, hL_tend, hL_bd⟩ := hC hN
  refine ⟨L, fun x₀ ↦ ?_, ?_, eulerDiffusivity_diag_eq v.toGeneralVelocityField σ
    (continuousCellCorrector_smooth _ σ hσ) (continuousCellCorrector_eq _ σ hσ) 0⟩
  · have hdiv := (hL_tend x₀).div_const (2 : ℝ)
    simpa only [div_div, mul_comm _ (2 : ℝ)] using hdiv
  · have heul : eulerDiffusivity v.toGeneralVelocityField
        (continuousCellCorrector v.toGeneralVelocityField σ hσ) σ 0 0 =
        (σ ^ 2 + 2 * ∫ p : SpaceTimeTorus 2,
          continuousCellCorrector v.toGeneralVelocityField σ hσ 0 p * v.val 0 p) / 2 := by
      simp only [eulerDiffusivity_apply, ↓reduceIte]
      have hcomm : (∫ p : SpaceTimeTorus 2, v.toGeneralVelocityField.val 0 p *
          continuousCellCorrector v.toGeneralVelocityField σ hσ 0 p) =
          ∫ p : SpaceTimeTorus 2,
            continuousCellCorrector v.toGeneralVelocityField σ hσ 0 p * v.val 0 p :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by
          dsimp only; rw [VelocityField.toGeneralVelocityField_val, mul_comm])
      rw [hcomm]
      ring
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [heul, ← sub_div, abs_div, h2]
    calc |L - (σ ^ 2 + 2 * ∫ p, _)| / 2 ≤ (C / (N : ℝ)) / 2 :=
          div_le_div_of_nonneg_right hL_bd zero_le_two
      _ = (C / 2) / (N : ℝ) := by ring

/-- **Remark (lines 743–745)**: analogous `O(1 / N)` convergence for the second component
`x^n_2` (`c = 1`) via the shifted drift `shiftedVel2 v (1 / N)` and Eulerian diffusivity
`D^E_{22}`. -/
theorem remark_4_4_second_component_convergence (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∃ L : ℝ,
        (∀ x₀ : Fin 2 → ℝ, Tendsto
          (fun n : ℕ ↦ (∫ ξ, (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 1) ^ 2
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) /
              ((n : ℝ) * (1 / (N : ℝ))))
          atTop (𝓝 L)) ∧
        |L - 2 * eulerDiffusivity v.toGeneralVelocityField
            (continuousCellCorrector v.toGeneralVelocityField σ hσ) σ 1 1| ≤ C / (N : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := effectiveDiffusivity_component_convergence v hσ 1
  refine ⟨C, hC_nn, fun {N} hN ↦ ?_⟩
  obtain ⟨L, hL_tend, hL_bd⟩ := hC hN
  have heul : 2 * eulerDiffusivity v.toGeneralVelocityField
      (continuousCellCorrector v.toGeneralVelocityField σ hσ) σ 1 1 =
      σ ^ 2 + 2 * ∫ p : SpaceTimeTorus 2,
        continuousCellCorrector v.toGeneralVelocityField σ hσ 1 p * v.val 1 p := by
    simp only [eulerDiffusivity_apply, ↓reduceIte]
    have hcomm : (∫ p : SpaceTimeTorus 2, v.toGeneralVelocityField.val 1 p *
        continuousCellCorrector v.toGeneralVelocityField σ hσ 1 p) =
        ∫ p : SpaceTimeTorus 2,
          continuousCellCorrector v.toGeneralVelocityField σ hσ 1 p * v.val 1 p :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only; rw [VelocityField.toGeneralVelocityField_val, mul_comm])
    rw [hcomm]
    ring
  exact ⟨L, hL_tend, heul ▸ hL_bd⟩

end Theorem4_4

end Papers.arxiv_2106_00953
