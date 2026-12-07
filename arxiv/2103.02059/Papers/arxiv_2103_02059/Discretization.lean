module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.Optimization.Control.DirectTranscription
public import Papers.arxiv_2103_02059.Formulations

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Non-Vacuity and Section 3 Discretization Convergence

This module establishes non-vacuity of `IsAdmissibleP3` and `IsAdmissibleP1` on the
Oshman–Davidson benchmark configuration (`v = 40`, `(x0, y0) = (5, 0)`, `θ0 = 0`,
`a = 5π/180`), and proves convergence of the Section 3 Euler
(`Dynamics.timeGridStep` / `Dynamics.timeGridNode`) and composite trapezoidal
(`intervalIntegral.compositeTrapezoidal`) discretizations of the Fisher information matrix and
Mayer objective along any `(P3)`-admissible trajectory from C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`).

## Main declarations

* `Papers.arxiv_2103_02059.oshmanDavidson_benchmark_admissible_P3`,
  `Papers.arxiv_2103_02059.oshmanDavidson_benchmark_admissible_P1`,
  `Papers.arxiv_2103_02059.oshmanDavidson_subrange_nonempty_and_bddBelow_P1`: concrete benchmark
  non-vacuity and well-posedness bounds.
* `Papers.arxiv_2103_02059.eulerRiemannSum`,
  `Papers.arxiv_2103_02059.eulerMayerObjective`,
  `Papers.arxiv_2103_02059.trapezoidalMayerObjective`,
  `Papers.arxiv_2103_02059.tendsto_euler_mayerObjective_P3`,
  `Papers.arxiv_2103_02059.tendsto_trapezoidal_mayerObjective_P3`: convergence of the Section 3
  Euler and composite trapezoidal discretizations.

## Source correspondence

* `bot6.tex`, Section 3 and Section 3.1 (Oshman–Davidson numerical
  benchmark parameters, Euler discretization, and composite trapezoidal objective evaluation for
  the 4-significant-figure objective values in Table 1).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_02059

/-! ### Benchmark non-vacuity and Section 3 discretizations -/

section BenchmarkAndDiscretization

/-- **Non-vacuity on the Oshman–Davidson `(P3)` benchmark**: for any time horizon `tf > 0`
(including `tf ∈ {50, 80, 100, 120, 140, 150, 155, 160}`), `IsAdmissibleP3` is inhabited on the
Oshman–Davidson parameters `v = 40`, `(x0, y0) = (5, 0)`, `θ0 = 0`, `a = 5π/180`. -/
theorem oshmanDavidson_benchmark_admissible_P3 {tf : ℝ} (htf : 0 < tf) :
    ∃ (s : Fin 6 → W12Interval tf) (u : LinfInterval tf),
      IsAdmissibleP3 tf 40 5 0 0 (5 * Real.pi / 180) s u := by
  let v : ℝ := 40
  let x0 : ℝ := 5
  let y0 : ℝ := 0
  let θ0 : ℝ := 0
  let a : ℝ := 5 * Real.pi / 180
  have hv : (0 : ℝ) < v := by norm_num [v]
  have ha : (0 : ℝ) ≤ a := by positivity
  let G : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦
    !₂[v, 0, 0, (5 + v * t) ^ 2 / (5 + v * t) ^ 4, 0, 0]
  have hpos_x : ∀ t ∈ Icc 0 tf, 0 < 5 + v * t := fun t ht ↦ by
    have : 0 ≤ v * t := mul_nonneg hv.le ht.1
    linarith
  have hG_c : ContinuousOn G (Icc 0 tf) := by
    have hden_ne : ∀ t ∈ Icc 0 tf, (5 + v * t) ^ 4 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 4 (hpos_x t ht).ne'
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)).div
        (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 4)) hden_ne
    · exact continuousOn_const
    · exact continuousOn_const
  have hG_memLp : MemLp G 2 (volume.restrict (Icc 0 tf)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_c
    exact MemLp.of_bound (hG_c.aestronglyMeasurable measurableSet_Icc) (max C 0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hC t ht).trans (le_max_left _ _))
  let x₀ : EuclideanSpace ℝ (Fin 6) := !₂[x0, y0, θ0, 0, 0, 0]
  let X : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, G τ
  have hX0 : X 0 = x₀ := by simp [X]
  have hX_eq : ∀ t ∈ Icc 0 tf, X t = X 0 + ∫ τ in (0 : ℝ)..t, G τ := fun t _ ↦ by
    rw [hX0]
  obtain ⟨s, hs_rep, -⟩ := exists_w12Vec_of_eq_add_intervalIntegral htf hG_memLp hX_eq
  let u : LinfInterval tf := 0
  have hX_coord : ∀ t ∈ Icc 0 tf, X t 0 = 5 + 40 * t ∧ X t 1 = 0 ∧ X t 2 = 0 := by
    intro t ht
    have hGi : IntervalIntegrable G volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hG_c.integrableOn_Icc).mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le htf.le ▸ ht))
    have hproj : ∀ i : Fin 6, X t i = x₀ i + ∫ τ in (0 : ℝ)..t, G τ i := fun i ↦ by
      change (x₀ + ∫ τ in (0 : ℝ)..t, G τ) i = x₀ i + ∫ τ in (0 : ℝ)..t, G τ i
      rw [PiLp.add_apply]
      congr 1
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hGi).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hproj 0]; simp [x₀, x0, G, v]; ring
    · rw [hproj 1]; simp [x₀, y0, G]
    · rw [hproj 2]; simp [x₀, θ0, G]
  refine ⟨s, u, ⟨htf, hv, ?_, ?_, ?_⟩, ha, ?_⟩
  · rw [hs_rep 0 (left_mem_Icc.mpr htf.le), hX0]
  · intro t ht
    have hrep := hs_rep t ht
    change (w12VecRep htf s t) 0 ^ 2 + (w12VecRep htf s t) 1 ^ 2 ≠ 0
    rw [hrep, (hX_coord t ht).1]
    have := hpos_x t ht
    nlinarith [sq_pos_of_pos this]
  · have hX_deriv :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        htf.le hG_c.integrableOn_Icc).mpr hX_eq).2
    have hIoo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hX_deriv
    have hu_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 tf), (u t : ℝ) = 0 := by
      have h_icc : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u t : ℝ) = 0 :=
        MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (Icc 0 tf))
      exact ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h_icc
    refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
    filter_upwards [hIoo, hu_zero, ae_restrict_mem measurableSet_Ioo] with t ht hu0 hmem
    have htIcc := Ioo_subset_Icc_self hmem
    have hev : X =ᶠ[𝓝 t] w12VecRep htf s := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with τ hτ
      exact (hs_rep τ (Ioo_subset_Icc_self hτ)).symm
    have hd := ht.congr_of_eventuallyEq hev.symm
    refine hd.congr_deriv ?_
    have hc := hX_coord t htIcc
    have hx_t : w12VecRep htf s t 0 = 5 + 40 * t := by
      have hrep := hs_rep t htIcc
      change (w12VecRep htf s t) 0 = 5 + 40 * t
      rw [hrep]
      exact hc.1
    have hy_t : w12VecRep htf s t 1 = 0 := by
      have hrep := hs_rep t htIcc
      change (w12VecRep htf s t) 1 = 0
      rw [hrep]
      exact hc.2.1
    have hθ_t : w12VecRep htf s t 2 = 0 := by
      have hrep := hs_rep t htIcc
      change (w12VecRep htf s t) 2 = 0
      rw [hrep]
      exact hc.2.2
    ext i; fin_cases i
    · change v = v * Real.cos (w12VecRep htf s t 2)
      rw [hθ_t, Real.cos_zero, mul_one]
    · change 0 = v * Real.sin (w12VecRep htf s t 2)
      rw [hθ_t, Real.sin_zero, mul_zero]
    · change 0 = (u t : ℝ) / v
      rw [hu0, zero_div]
    · change (5 + v * t) ^ 2 / (5 + v * t) ^ 4 =
        (w12VecRep htf s t 0) ^ 2 / (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2
      rw [hx_t, hy_t]
      have hpos_xt : 0 < 5 + 40 * t := hpos_x t htIcc
      dsimp only [v]
      field_simp [hpos_xt.ne']
      ring
    · change 0 = (w12VecRep htf s t 1) ^ 2 / (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2
      rw [hy_t]; ring
    · change 0 = (w12VecRep htf s t 0 * w12VecRep htf s t 1) /
        (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2
      rw [hy_t]; ring
  · have hu_zero : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u t : ℝ) = 0 := by
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (Icc 0 tf))] with t ht0
      exact ht0
    filter_upwards [hu_zero] with t ht0
    rw [ht0, abs_zero]
    positivity

/-- **Non-vacuity on the Oshman–Davidson `(P1)` benchmark**: for any `tf > 0` (including
`tf ∈ {12.5, 25, 50, 75, 100, 112.5, 118.75}`), `IsAdmissibleP1` is inhabited on `v = 40`,
`(x0, y0) = (5, 0)`. -/
theorem oshmanDavidson_benchmark_admissible_P1 {tf : ℝ} (htf : 0 < tf) :
    ∃ (st : Fin 5 → W12Interval tf) (θ : L2Interval tf),
      IsAdmissibleP1 tf 40 5 0 st θ := by
  obtain ⟨s, u, hs⟩ := oshmanDavidson_benchmark_admissible_P3 htf
  obtain ⟨st, θ, hst, -, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs.1
  exact ⟨st, θ, hst⟩

/-- **Well-posedness on the sub-range Oshman–Davidson `(P1)` benchmark**: for any horizon
`0 < tf < 125` (including `tf ∈ {12.5, 25, 50, 75, 100, 112.5, 118.75}` in SI units `v = 40` m/s
and `(x0, y0) = (5000, 0)` m, where `v * tf < 5000`), the set of `(P1)` Mayer objective values is
nonempty and bounded below. -/
theorem oshmanDavidson_subrange_nonempty_and_bddBelow_P1 {tf : ℝ} (htf0 : 0 < tf)
    (htf : tf < 125) :
    {r : ℝ | ∃ st θ, IsAdmissibleP1 tf 40 5000 0 st θ ∧ r = mayerObjectiveP1 tf st}.Nonempty ∧
      BddBelow {r : ℝ | ∃ st θ, IsAdmissibleP1 tf 40 5000 0 st θ ∧ r = mayerObjectiveP1 tf st} := by
  have hv : (0 : ℝ) < 40 := by norm_num
  have hr : 40 * tf < √((5000 : ℝ) ^ 2 + 0 ^ 2) := by
    have hsq : √((5000 : ℝ) ^ 2 + 0 ^ 2) = 5000 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
    linarith
  obtain ⟨st, θ, hst⟩ := nonempty_admissible_P1_of_lt_initial_range htf0 hv hr
  exact ⟨⟨mayerObjectiveP1 tf st, st, θ, hst, rfl⟩,
    bddBelow_mayerObjectiveP1_of_lt_initial_range htf0 hv hr⟩

/-- Left-endpoint Euler Riemann sum of `f` on `[a, b]` with `N` uniform subintervals on the
canonical `Dynamics.timeGridStep` / `Dynamics.timeGridNode` uniform grid. -/
def eulerRiemannSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  Dynamics.timeGridStep a b N * ∑ k ∈ Finset.range N, f (Dynamics.timeGridNode a b N k)

/-- Definitional unfolding of `eulerRiemannSum`. -/
theorem eulerRiemannSum_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    eulerRiemannSum f a b N =
      Dynamics.timeGridStep a b N * ∑ k ∈ Finset.range N, f (Dynamics.timeGridNode a b N k) := rfl

/-- Discretized Mayer objective along `(x, y)` on `[0, tf]` using `N` Euler quadrature steps. -/
def eulerMayerObjective (tf : ℝ) (x y : ℝ → ℝ) (N : ℕ) : ℝ :=
  let z1 := eulerRiemannSum (fisherIntegrand22 x y) 0 tf N
  let z2 := eulerRiemannSum (fisherIntegrand11 x y) 0 tf N
  let z3 := eulerRiemannSum (fisherIntegrand12 x y) 0 tf N
  mayerObjective z1 z2 z3

/-- Definitional unfolding of `eulerMayerObjective`. -/
theorem eulerMayerObjective_def (tf : ℝ) (x y : ℝ → ℝ) (N : ℕ) :
    eulerMayerObjective tf x y N =
      mayerObjective (eulerRiemannSum (fisherIntegrand22 x y) 0 tf N)
        (eulerRiemannSum (fisherIntegrand11 x y) 0 tf N)
        (eulerRiemannSum (fisherIntegrand12 x y) 0 tf N) := rfl

/-- Discretized Mayer objective along `(x, y)` on `[0, tf]` using `N` composite trapezoidal steps
(`intervalIntegral.compositeTrapezoidal`). -/
def trapezoidalMayerObjective (tf : ℝ) (x y : ℝ → ℝ) (N : ℕ) : ℝ :=
  let z1 := intervalIntegral.compositeTrapezoidal (fisherIntegrand22 x y) 0 tf N
  let z2 := intervalIntegral.compositeTrapezoidal (fisherIntegrand11 x y) 0 tf N
  let z3 := intervalIntegral.compositeTrapezoidal (fisherIntegrand12 x y) 0 tf N
  mayerObjective z1 z2 z3

/-- Definitional unfolding of `trapezoidalMayerObjective`. -/
theorem trapezoidalMayerObjective_def (tf : ℝ) (x y : ℝ → ℝ) (N : ℕ) :
    trapezoidalMayerObjective tf x y N =
      mayerObjective (intervalIntegral.compositeTrapezoidal (fisherIntegrand22 x y) 0 tf N)
        (intervalIntegral.compositeTrapezoidal (fisherIntegrand11 x y) 0 tf N)
        (intervalIntegral.compositeTrapezoidal (fisherIntegrand12 x y) 0 tf N) := rfl

private lemma sum_intervalIntegral_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ∫ t in (a + k * ((b - a) / (n + 1 : ℕ)))..(a + (k + 1 : ℕ) * ((b - a) / (n + 1 : ℕ))),
          f t =
      ∫ t in a..b, f t := by
  set h : ℝ := (b - a) / (n + 1 : ℕ)
  let p : ℕ → ℝ := fun k ↦ a + k * h
  have hp_mem : ∀ k ≤ n + 1, p k ∈ Icc a b := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hk
    have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh), ?_⟩
    have hmul : (k : ℝ) * h ≤ (n + 1 : ℕ) * h := mul_le_mul_of_nonneg_right hk' hh
    have hfull : (n + 1 : ℕ) * h = b - a := by
      dsimp only [h]
      field_simp [Nat.cast_add_one_ne_zero n]
    linarith
  have hint_sub : ∀ k < n + 1, IntervalIntegrable f volume (p k) (p (k + 1)) := fun k hk ↦ by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ?_).mpr
      (hf.mono (Icc_subset_Icc (hp_mem k hk.le).1 (hp_mem (k + 1) hk).2)).integrableOn_Icc
    dsimp only [p, h]
    have hh : 0 ≤ (b - a) / (n + 1 : ℕ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := p) hint_sub
  rw [hsum]
  have hp0 : p 0 = a := by simp [p]
  have hpN : p (n + 1) = b := by
    dsimp only [p, h]
    field_simp [Nat.cast_add_one_ne_zero n]
    ring
  rw [hp0, hpN]

private lemma tendsto_riemannSum_generic {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (c : ℕ → ℝ) (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ ↦ ((b - a) / (n + 1 : ℕ)) *
        ∑ k ∈ Finset.range (n + 1), f (a + (k + c k) * ((b - a) / (n + 1 : ℕ))))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_bd⟩ := huc (ε / (2 * (b - a + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set h : ℝ := (b - a) / (n + 1 : ℕ)
  have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hh_lt : h < δ := by
    have hn1 : (n + 1 : ℝ) > (b - a) / δ := by
      have : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    have hlt := (div_lt_iff₀ hδ).mp hn1
    push_cast at hlt ⊢
    linarith
  let p : ℕ → ℝ := fun k ↦ a + k * h
  let ξ : ℕ → ℝ := fun k ↦ a + (k + c k) * h
  have hp_mem : ∀ k ≤ n + 1, p k ∈ Icc a b := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hk
    have hfull : (n + 1 : ℕ) * h = b - a := by
      dsimp only [h]; field_simp [Nat.cast_add_one_ne_zero n]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_nonneg), ?_⟩
    have : (k : ℝ) * h ≤ (n + 1 : ℕ) * h := mul_le_mul_of_nonneg_right hk' hh_nonneg
    linarith
  have hξ_mem : ∀ k < n + 1, ξ k ∈ Icc (p k) (p (k + 1)) := fun k _ ↦ by
    have hck := hc k
    dsimp only [ξ, p]
    push_cast
    constructor <;> nlinarith [hck.1, hck.2]
  have hsum_eq : ((b - a) / (n + 1 : ℕ)) * ∑ k ∈ Finset.range (n + 1), f (ξ k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in (p k)..(p (k + 1)), f (ξ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : p (k + 1) - p k = h := by dsimp only [p]; push_cast; ring
    rw [hlen]
  rw [Real.dist_eq, hsum_eq, ← sum_intervalIntegral_eq hab hf n, ← Finset.sum_sub_distrib]
  have hnorm_sum : |∑ k ∈ Finset.range (n + 1),
        ((∫ _ in (p k)..(p (k + 1)), f (ξ k)) - ∫ t in (p k)..(p (k + 1)), f t)| ≤
      ∑ k ∈ Finset.range (n + 1),
        |(∫ _ in (p k)..(p (k + 1)), f (ξ k)) - ∫ t in (p k)..(p (k + 1)), f t| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |(∫ _ in (p k)..(p (k + 1)), f (ξ k)) - ∫ t in (p k)..(p (k + 1)), f t| ≤
        h * (ε / (2 * (b - a + 1))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle_p : p k ≤ p (k + 1) := (hξ_mem k hk).1.trans (hξ_mem k hk).2
    have hi_f : IntervalIntegrable f volume (p k) (p (k + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle_p).mpr
        (hf.mono (Icc_subset_Icc (hp_mem k hk.le).1 (hp_mem (k + 1) hk).2)).integrableOn_Icc
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hi_f]
    have hbd : ∀ t ∈ uIoc (p k) (p (k + 1)), ‖f (ξ k) - f t‖ ≤ ε / (2 * (b - a + 1)) := by
      intro t ht
      rw [uIoc_of_le hle_p] at ht
      have hξIcc : ξ k ∈ Icc a b :=
        ⟨(hp_mem k hk.le).1.trans (hξ_mem k hk).1, (hξ_mem k hk).2.trans (hp_mem (k + 1) hk).2⟩
      have htIcc : t ∈ Icc a b :=
        ⟨(hp_mem k hk.le).1.trans ht.1.le, ht.2.trans (hp_mem (k + 1) hk).2⟩
      have hdist : dist (ξ k) t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : p (k + 1) - p k = h := by dsimp only [p]; push_cast; ring
        have h1 : p k ≤ ξ k := (hξ_mem k hk).1
        have h2 : ξ k ≤ p (k + 1) := (hξ_mem k hk).2
        constructor <;> linarith [ht.1, ht.2]
      exact (huc_bd (ξ k) hξIcc t htIcc hdist).le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |p (k + 1) - p k| = h := by
      have hlen' : p (k + 1) - p k = h := by dsimp only [p]; push_cast; ring
      rw [hlen', abs_of_nonneg hh_nonneg]
    rw [hlen] at hint_bd
    simpa [Real.norm_eq_abs, mul_comm] using hint_bd
  have hsum_le : ∑ k ∈ Finset.range (n + 1),
        |(∫ _ in (p k)..(p (k + 1)), f (ξ k)) - ∫ t in (p k)..(p (k + 1)), f t| ≤
      (b - a) * (ε / (2 * (b - a + 1))) := by
    calc ∑ k ∈ Finset.range (n + 1),
          |(∫ _ in (p k)..(p (k + 1)), f (ξ k)) - ∫ t in (p k)..(p (k + 1)), f t|
      _ ≤ ∑ _k ∈ Finset.range (n + 1), h * (ε / (2 * (b - a + 1))) := Finset.sum_le_sum hterm
      _ = (n + 1 : ℕ) * (h * (ε / (2 * (b - a + 1)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (b - a) * (ε / (2 * (b - a + 1))) := by
          dsimp only [h]; field_simp [Nat.cast_add_one_ne_zero n]
  have hlt_eps : (b - a) * (ε / (2 * (b - a + 1))) < ε := by
    have hpos_den : 0 < b - a + 1 := by linarith
    have : (b - a) / (2 * (b - a + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc (b - a) * (ε / (2 * (b - a + 1))) = ((b - a) / (2 * (b - a + 1))) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right this hε
      _ = ε := one_mul ε
  exact (hnorm_sum.trans hsum_le).trans_lt hlt_eps

/-- Convergence of the Euler Riemann sum on `[a, b]` for any continuous function `f`. -/
theorem tendsto_eulerRiemannSum {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun N : ℕ ↦ eulerRiemannSum f a b (N + 1)) atTop (𝓝 (∫ t in a..b, f t)) := by
  have h := tendsto_riemannSum_generic hab hf (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  refine h.congr fun n ↦ ?_
  simp [eulerRiemannSum, Dynamics.timeGridStep_apply, Dynamics.timeGridNode_apply]

/-- Convergence of the canonical composite trapezoidal rule `intervalIntegral.compositeTrapezoidal`
on `[a, b]` for any continuous function `f`. -/
theorem tendsto_compositeTrapezoidal_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun N : ℕ ↦ intervalIntegral.compositeTrapezoidal f a b (N + 1))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  have he := tendsto_eulerRiemannSum hab hf
  have hr := tendsto_riemannSum_generic hab hf (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  have havg := (he.add hr).div_const 2
  rw [add_self_div_two] at havg
  refine havg.congr fun n ↦ ?_
  rw [intervalIntegral.compositeTrapezoidal_def, eulerRiemannSum_def]
  simp only [Dynamics.timeGridStep_apply, Dynamics.timeGridNode_apply,
    intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalStep_def,
    intervalIntegral.trapezoidalNode_def, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma tendsto_mayerObjective_P3_of_quadrature {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u)
    (Q : (ℝ → ℝ) → ℝ → ℝ → ℕ → ℝ)
    (hQ_tendsto : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 tf) →
      Tendsto (fun N : ℕ ↦ Q f 0 tf (N + 1)) atTop (𝓝 (∫ t in (0 : ℝ)..tf, f t)))
    (hQ_neg : ∀ (f : ℝ → ℝ) (N : ℕ), Q (fun t ↦ -f t) 0 tf N = -Q f 0 tf N) :
    let rep := w12VecRep hs.1.1 s
    let x := fun t ↦ rep t 0
    let y := fun t ↦ rep t 1
    Tendsto (fun N : ℕ ↦
        mayerObjective (Q (fisherIntegrand22 x y) 0 tf (N + 1))
          (Q (fisherIntegrand11 x y) 0 tf (N + 1))
          (Q (fisherIntegrand12 x y) 0 tf (N + 1)))
      atTop (𝓝 (mayerObjectiveP3 tf s)) := by
  have hs' := hs
  obtain ⟨htf, -, -, hnc, -⟩ := hs'.1
  set rep := w12VecRep htf s
  let x := fun t ↦ rep t 0
  let y := fun t ↦ rep t 1
  have hx_c : ContinuousOn x (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hy_c : ContinuousOn y (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hden_c : ContinuousOn (fun t ↦ (x t ^ 2 + y t ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx_c.pow 2).add (hy_c.pow 2)).pow 2
  have hden_ne : ∀ t ∈ Icc 0 tf, (x t ^ 2 + y t ^ 2) ^ 2 ≠ 0 :=
    fun t ht ↦ pow_ne_zero 2 (hnc t ht)
  have h1 := hQ_tendsto ((hx_c.pow 2).div hden_c hden_ne)
  have h2 := hQ_tendsto ((hy_c.pow 2).div hden_c hden_ne)
  have h3 := hQ_tendsto ((hx_c.mul hy_c).div hden_c hden_ne)
  have h3_neg : Tendsto (fun N : ℕ ↦ Q (fisherIntegrand12 x y) 0 tf (N + 1)) atTop
      (𝓝 (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t)) := by
    have hfun : fisherIntegrand12 x y = fun t ↦ -(x t * y t / (x t ^ 2 + y t ^ 2) ^ 2) := by
      ext t; simp [fisherIntegrand12_def, neg_div]
    rw [hfun]
    have hcongr : (fun N : ℕ ↦ Q (fun t ↦ -(x t * y t / (x t ^ 2 + y t ^ 2) ^ 2)) 0 tf (N + 1)) =
        fun N ↦ -Q (fun t ↦ x t * y t / (x t ^ 2 + y t ^ 2) ^ 2) 0 tf (N + 1) :=
      funext fun N ↦ hQ_neg _ (N + 1)
    rw [hcongr]
    simp_rw [intervalIntegral.integral_neg]
    exact h3.neg
  have hdet := det_fisherMatrix_eq_P3 (σ := 1) hs
  have hz1 : rep tf 3 = ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t := by
    have h := hdet.2.1
    rw [fisherMatrix_11] at h
    simpa only [one_pow, inv_one, one_mul] using h.symm
  have hz2 : rep tf 4 = ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t := by
    have h := hdet.1
    rw [fisherMatrix_00] at h
    simpa only [one_pow, inv_one, one_mul] using h.symm
  have hz3 : rep tf 5 = -(∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) := by
    have h := hdet.2.2.1
    rw [fisherMatrix_01'] at h
    have h' : rep tf 5 = ∫ t in (0 : ℝ)..tf,
        (fun t ↦ x t * y t / (x t ^ 2 + y t ^ 2) ^ 2) t := by
      simpa only [one_pow, inv_one, one_mul, neg_inj] using h.symm
    rw [h']
    simp [fisherIntegrand12_def, neg_div, intervalIntegral.integral_neg]
  have hz3_sq : rep tf 5 ^ 2 = (∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) ^ 2 := by
    rw [hz3, neg_sq]
  have hlim : Tendsto (fun N : ℕ ↦
      mayerObjective (Q (fisherIntegrand22 x y) 0 tf (N + 1))
        (Q (fisherIntegrand11 x y) 0 tf (N + 1))
        (Q (fisherIntegrand12 x y) 0 tf (N + 1))) atTop
      (𝓝 ((∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t) ^ 2 -
        (∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t) *
          ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t)) :=
    (h3_neg.pow 2).sub (h1.mul h2)
  rw [← hz1, ← hz2, ← hz3_sq] at hlim
  rw [mayerObjectiveP3_of_pos htf, mayerObjective_def]
  exact hlim

/-- Convergence of the Euler-discretized Mayer objective to `mayerObjectiveP3 tf s` along any
`(P3)`-admissible trajectory. -/
theorem tendsto_euler_mayerObjective_P3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u) :
    Tendsto (fun N : ℕ ↦
        eulerMayerObjective tf
          (fun t ↦ w12VecRep hs.1.1 s t 0) (fun t ↦ w12VecRep hs.1.1 s t 1) (N + 1))
      atTop (𝓝 (mayerObjectiveP3 tf s)) :=
  tendsto_mayerObjective_P3_of_quadrature hs eulerRiemannSum
    (fun hf ↦ tendsto_eulerRiemannSum hs.1.1.le hf)
    fun f N ↦ by simp [eulerRiemannSum, Finset.sum_neg_distrib]

/-- Convergence of the composite trapezoidal Mayer objective
(`intervalIntegral.compositeTrapezoidal`) to `mayerObjectiveP3 tf s` along any `(P3)`-admissible
trajectory. -/
theorem tendsto_trapezoidal_mayerObjective_P3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u) :
    Tendsto (fun N : ℕ ↦
        trapezoidalMayerObjective tf
          (fun t ↦ w12VecRep hs.1.1 s t 0) (fun t ↦ w12VecRep hs.1.1 s t 1) (N + 1))
      atTop (𝓝 (mayerObjectiveP3 tf s)) :=
  tendsto_mayerObjective_P3_of_quadrature hs intervalIntegral.compositeTrapezoidal
    (fun hf ↦ tendsto_compositeTrapezoidal_of_continuousOn hs.1.1.le hf)
    fun f N ↦ intervalIntegral.compositeTrapezoidal_neg f 0 tf N

end BenchmarkAndDiscretization

end Papers.arxiv_2103_02059
