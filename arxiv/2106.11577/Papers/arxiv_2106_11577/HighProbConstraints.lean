module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Zhang, Yule Zhang, Jia Wu, Xiantao
   Xiao, "Solving Stochastic Optimization with Expectation Constraints Efficiently by a
   Stochastic Augmented Lagrangian-Type Algorithm", arXiv:2106.11577v3,
   https://arxiv.org/abs/2106.11577. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11577.BasicProperties
public import PaperLib.Probability.Martingale.QueueDrift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2106_11577.ExpectedRates
import TauCeti.Probability.Independence.CondExp

/-!
# High-Probability Constraint Violation Bounds for SLPMM

Light-tail martingale concentration for the stochastic constraint functions, simultaneous
high-probability maximum bound on the dual multiplier norms via a last-exit / first-hit crossing
decomposition, and `O(log K / √K)` high-probability constraint violation bound for the
Cesàro-averaged SLPMM iterate for Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao, *Solving
Stochastic Optimization with Expectation Constraints Efficiently by a Stochastic Augmented
Lagrangian-Type Algorithm* (`arXiv:2106.11577v3`).

## Main declarations

* `Papers.arxiv_2106_11577.measureReal_avg_gVec_sub_G_ge_le_exp`: light-tail martingale
  concentration for the empirical constraint noise along the SLPMM primal iterates.
* `Papers.arxiv_2106_11577.measureReal_exists_le_norm_slpmmDual_ge_le`: simultaneous
  crossing-interval maximum-norm bound on `‖λ^k‖` over `0 ≤ k ≤ K`.
* `Papers.arxiv_2106_11577.high_prob_constraint_rate`: `O(log K / √K)` high-probability
  constraint violation bound for `1 ≤ K` and `0 ≤ ρ` with exact constants `θ₁, θ₂, θ₃, θ₄`.

## Source correspondence

* Section 4 (``, ``): `measureReal_avg_gVec_sub_G_ge_le_exp`.
* Section 4, Theorem 2 (``, ``, ``):
  `measureReal_exists_le_norm_slpmmDual_ge_le`, `high_prob_constraint_rate` (proving the exact
  printed statement of Theorem 2 with linear `β₀` in `θ₁` and `θ₃`, generalized from
  `K > max(1, p κ_g^2 / 2)` to `1 ≤ K`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2106_11577

/-! ### Elementary numerical bounds -/

section Constants

private lemma one_sub_exp_le_zero_of_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    1 - Real.exp (-ρ ^ 2 / 3) - Real.exp (-ρ) ≤ 0 := by
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith
  have he13 : Real.exp (1 / 3 : ℝ) < 7 / 5 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 3
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num] at hpow
    linarith [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) < (7 / 5 : ℝ) ^ 3 by norm_num]
  have hprod13 : Real.exp (-1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add, show (-1 / 3 : ℝ) + (1 / 3 : ℝ) = 0 by norm_num, Real.exp_zero]
  have hprod1 : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_m13 : (5 / 7 : ℝ) < Real.exp (-1 / 3 : ℝ) := by
    nlinarith [Real.exp_pos (-1 / 3 : ℝ)]
  have hexp_m1 : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
    nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_one_lt_d9]
  linarith [Real.exp_le_exp.mpr (show (-1 / 3 : ℝ) ≤ -ρ ^ 2 / 3 by linarith),
    Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ -ρ by linarith)]

private lemma log_thirty_two_gt : (17 / 5 : ℝ) < Real.log 32 := by
  have he1 : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
  have he17 : Real.exp 17 < (32 : ℝ) ^ 5 := by
    rw [show (17 : ℝ) = (17 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by norm_num)).trans (by norm_num)
  have he34 : Real.exp (17 / 5 : ℝ) < 32 := by
    by_contra! hge
    have hp := pow_le_pow_left₀ (by norm_num) hge 5
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (17 / 5 : ℝ) = 17 by norm_num] at hp
    linarith
  rw [← Real.log_exp (17 / 5 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) he34

private lemma two_mul_log_add_one_le {K : ℕ} (hK : 1 ≤ K) :
    2 * Real.log ((K : ℝ) + 1) ≤ (4 / 5) * Real.sqrt (K : ℝ) + 19 / 5 := by
  have he1 : (271 / 100 : ℝ) < Real.exp 1 :=
    (by norm_num : (271 / 100 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have he7 : (5 : ℝ) ^ 4 < Real.exp 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (5 : ℝ) ^ 4 < (271 / 100 : ℝ) ^ 7).trans
      (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have hlog5 : Real.log 5 < 7 / 4 := by
    rw [← Real.log_exp (7 / 4 : ℝ)]
    refine Real.log_lt_log (by norm_num) ?_
    by_contra! hle
    have hp := pow_le_pow_left₀ (Real.exp_nonneg _) hle 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (7 / 4 : ℝ) = 7 by norm_num] at hp
    linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  set s : ℝ := Real.sqrt ((K : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_le : s ≤ Real.sqrt (K : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (K : ℝ) + 1)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (K : ℝ)), Real.sqrt_nonneg (K : ℝ)]
  have hlog_eq : Real.log ((K : ℝ) + 1) = 2 * (Real.log (s / 5) + Real.log 5) := by
    have hs2 : (K : ℝ) + 1 = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hsplit : Real.log (s / 5) + Real.log 5 = Real.log s := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
    rw [hs2, Real.log_pow, hsplit]; ring
  linarith [Real.log_le_sub_one_of_pos (div_pos hs_pos (by norm_num : (0 : ℝ) < 5))]

end Constants

/-! ### Measure-theoretic and Euclidean helpers -/

section Helpers

variable {n p : ℕ} {Ξ Ω : Type*}

private lemma nonempty_of_prob [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Nonempty Ω := by
  by_contra! hemp
  exact one_ne_zero ((measure_univ (μ := P)).symm.trans
    (by simp [Set.univ_eq_empty_iff.mpr hemp]))

private lemma isProbabilityMeasure_of_map [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {Y : Ω → Ξ} (hY : Measurable Y) (hid : Measure.map Y P = Pξ) :
    IsProbabilityMeasure Pξ := by
  refine ⟨?_⟩
  rw [← hid, Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma euclidean_norm_sq_eq_sum {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ i : Fin m, (y.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma abs_ofLp_le_norm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |y.ofLp i| ≤ ‖y‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg y), euclidean_norm_sq_eq_sum]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma norm_le_sum_ofLp_of_nonneg {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : ∀ i : Fin m, 0 ≤ y.ofLp i) :
    ‖y‖ ≤ ∑ i : Fin m, y.ofLp i := by
  have hsum_nn : 0 ≤ ∑ i : Fin m, y.ofLp i := Finset.sum_nonneg fun i _ ↦ hy i
  have hsq : ∀ s : Finset (Fin m), ∑ i ∈ s, (y.ofLp i) ^ 2 ≤ (∑ i ∈ s, y.ofLp i) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith [Finset.sum_nonneg (s := s) fun i _ ↦ hy i, hy a]
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq hsum_nn, euclidean_norm_sq_eq_sum]
  exact Real.sqrt_le_sqrt (hsq Finset.univ)

private lemma integrable_G_of_bdd [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hG_meas : Measurable (Function.uncurry G))
    {νg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    Integrable (G x) Pξ :=
  Integrable.of_bound
    (hG_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
    νg (Filter.Eventually.of_forall fun z ↦ hG_bdd x hx z)

private lemma norm_gVec_le [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {νg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    ‖gVec Pξ G x‖ ≤ νg := by
  rw [gVec_def]
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := Pξ)
    (Filter.Eventually.of_forall fun z ↦ hG_bdd x hx z)

private lemma integrable_and_integral_finset_sum {ι : Type*} [MeasurableSpace Ξ]
    (Pξ : Measure Ξ) (s : Finset ι) {f : ι → Ξ → ℝ} (hf : ∀ j ∈ s, Integrable (f j) Pξ) :
    Integrable (fun z ↦ ∑ j ∈ s, f j z) Pξ ∧
      ∫ z, (∑ j ∈ s, f j z) ∂Pξ = ∑ j ∈ s, ∫ z, f j z ∂Pξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfun : (fun z ↦ ∑ j ∈ insert a s, f j z) = fun z ↦ f a z + ∑ j ∈ s, f j z :=
      funext fun _ ↦ Finset.sum_insert ha
    exact ⟨hfun ▸ hfa.add h1, by rw [hfun, integral_add hfa h1, Finset.sum_insert ha, h2]⟩

private lemma condExp_comp_xi_ae_eq {α : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    (k : ℕ) {X : Ω → α} (hX : Measurable[prefixFiltration ξ hξ k] X)
    {f : α × Ξ → ℝ} (hf : StronglyMeasurable f)
    (hint : Integrable (fun ω ↦ f (X ω, ξ k ω)) P) :
    P[fun ω ↦ f (X ω, ξ k ω) | prefixFiltration ξ hξ k] =ᵐ[P]
      fun ω ↦ ∫ z, f (X ω, z) ∂Pξ := by
  have hind : Indep (MeasurableSpace.comap (ξ k) inferInstance) (prefixFiltration ξ hξ k) P :=
    (hξ_indep.indep_prefixFiltration hξ k).symm
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((prefixFiltration ξ hξ).le k) hX (hξ k) hind hf hint] with ω hω
  rw [hω, hξ_ident k]

private lemma measureReal_ge_le_exp_of_mgf [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} {M B a V : ℝ}
    (hS_meas : AEStronglyMeasurable S P) (hS_bdd : ∀ ω, |S ω| ≤ M)
    (hB : 0 < B) (ha : 0 < a) (hV : 0 < V)
    (hmgf : ∀ r : ℝ, 0 ≤ r → ∫ ω, Real.exp (r * S ω) ∂P ≤ Real.exp (a * r ^ 2 * V)) :
    P.real {ω | B ≤ S ω} ≤ Real.exp (-(B ^ 2 / (4 * a * V))) := by
  set r : ℝ := B / (2 * a * V)
  have hr : 0 ≤ r := by positivity
  have hexp_int : Integrable (fun ω ↦ Real.exp (r * S ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hS_meas.const_mul r))
      (Real.exp (r * M)) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS_bdd ω)) hr))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hexp_int (Real.exp (r * B))
  have hsub : {ω | B ≤ S ω} ⊆ {ω | Real.exp (r * B) ≤ Real.exp (r * S ω)} :=
    fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hr)
  have hmeas : Real.exp (r * B) * P.real {ω | B ≤ S ω} ≤ Real.exp (a * r ^ 2 * V) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans (hmgf r hr))
  have hdiv : P.real {ω | B ≤ S ω} ≤ Real.exp (a * r ^ 2 * V - r * B) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmeas
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp only [r]; field_simp [ha.ne', hV.ne']; ring

end Helpers

/-! ### Light-tail constraint average concentration -/

section LightTailConcentration

variable {n p : ℕ} {Ξ Ω : Type*}

private lemma abs_le_mul_exp_sq_div {σc : ℝ} (hσc : 0 < σc) (u : ℝ) :
    |u| ≤ σc * Real.exp (u ^ 2 / σc ^ 2) := by
  set t : ℝ := u / σc
  have habs : |u| = σc * |t| := by
    dsimp only [t]; rw [abs_div, abs_of_pos hσc]; field_simp [hσc.ne']
  rw [habs, show u ^ 2 / σc ^ 2 = t ^ 2 by dsimp only [t]; rw [div_pow]]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (|t| - 1), sq_abs t, Real.add_one_le_exp (t ^ 2)]) hσc.le

/-- Under the light-tail constraint assumption, the empirical average constraint noise
`(1 / K) ∑_{k=0}^{K-1} (g_i(x^k) - G_i(x^k, ξ^k))` exceeds `ρ σ_c / √K` with probability at most
`exp(-ρ² / 3)`. -/
theorem measureReal_avg_gVec_sub_G_ge_le_exp [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ j : Fin p, Measurable (Function.uncurry fun x z ↦ v x z j))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σc : ℝ} (hσc : 0 < σc) (i : Fin p)
    (hG_int : ∀ x ∈ C, Integrable (G x) Pξ)
    (hG_exp : ∀ x ∈ C,
      Integrable (fun z ↦ Real.exp (((G x z).ofLp i - (gVec Pξ G x).ofLp i) ^ 2 / σc ^ 2)) Pξ)
    (hG_lt : ∀ x ∈ C,
      ∫ z, Real.exp (((G x z).ofLp i - (gVec Pξ G x).ofLp i) ^ 2 / σc ^ 2) ∂Pξ ≤ Real.exp 1)
    {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.real {ω | ρ * σc / Real.sqrt (K : ℝ) ≤
        (1 / (K : ℝ)) *
          ∑ k ∈ Finset.range K, (gVec Pξ G (slpmmPrimal C G v0 v σ α x0 ξ k ω)).ofLp i -
        (1 / (K : ℝ)) *
          ∑ k ∈ Finset.range K, (G (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω)).ofLp i} ≤
      Real.exp (-ρ ^ 2 / 3) := by
  have hPξ_prob : IsProbabilityMeasure Pξ := isProbabilityMeasure_of_map (hξ 0) (hξ_ident 0)
  let ℱ := prefixFiltration ξ hξ
  let xk := fun k ω ↦ slpmmPrimal C G v0 v σ α x0 ξ k ω
  let dPair : ↥C × Ξ → ℝ := fun q ↦ (gVec Pξ G q.1.1).ofLp i - (G q.1.1 q.2).ofLp i
  let hPair : ↥C × Ξ → ℝ := fun q ↦
    Real.exp (((G q.1.1 q.2).ofLp i - (gVec Pξ G q.1.1).ofLp i) ^ 2 / σc ^ 2)
  have hq1_meas : Measurable (fun q : ↥C × Ξ ↦ q.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hdPair_meas : Measurable dPair :=
    (((PiLp.continuous_apply 2 _ i).measurable.comp
      (stronglyMeasurable_gVec hG_meas).measurable).comp hq1_meas).sub
      ((PiLp.continuous_apply 2 _ i).measurable.comp
        (hG_meas.comp (hq1_meas.prodMk measurable_snd)))
  have hdPair_sm : StronglyMeasurable dPair := hdPair_meas.stronglyMeasurable
  have hhPair_sm : StronglyMeasurable hPair := by
    have heq : hPair = fun q ↦ Real.exp (dPair q ^ 2 / σc ^ 2) := by
      ext q; dsimp only [hPair, dPair]; congr 2; ring
    rw [heq]
    exact (Real.continuous_exp.measurable.comp
      ((hdPair_meas.pow_const 2).div_const (σc ^ 2))).stronglyMeasurable
  let D : ℕ → Ω → ℝ := fun k ω ↦ (gVec Pξ G (xk k ω)).ofLp i - (G (xk k ω) (ξ k ω)).ofLp i
  have hkey : ∀ k < K,
      StronglyMeasurable[ℱ (k + 1)] (D k) ∧
      Integrable (D k) P ∧
      P[D k | ℱ k] =ᵐ[P] 0 ∧
      Integrable (fun ω ↦ Real.exp (D k ω ^ 2 / σc ^ 2)) P ∧
      P[fun ω ↦ Real.exp (D k ω ^ 2 / σc ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1 := by
    intro k _
    let Xk : Ω → ↥C := fun ω ↦
      ⟨xk k ω, slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω⟩
    have hXk_meas : Measurable[ℱ k] Xk :=
      ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
        hσ hα x0 hξ k).fst).subtype_mk
    have hXk_amb : Measurable Xk := hXk_meas.mono (ℱ.le k) le_rfl
    have hξk_succ : Measurable[ℱ (k + 1)] (ξ k) := measurable_prefixFiltration_succ ξ hξ k
    have hDk_meas : StronglyMeasurable[ℱ (k + 1)] (D k) :=
      (hdPair_sm.measurable.comp
        ((hXk_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk hξk_succ)).stronglyMeasurable
    have hindep : Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P :=
      (hξ_indep.indep_prefixFiltration hξ k).symm
    have hprod_map : P.map (fun ω ↦ (Xk ω, ξ k ω)) = (P.map Xk).prod Pξ := by
      have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le k)
        hXk_meas (hξ k) hindep MeasurableSet.univ
      simpa [Measure.restrict_univ, hξ_ident k] using h
    have hPXk_prob : IsProbabilityMeasure (P.map Xk) :=
      isProbabilityMeasure_of_map hXk_amb rfl
    have hhPair_prod_int : Integrable hPair ((P.map Xk).prod Pξ) := by
      refine ⟨hhPair_sm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have henorm : (fun q : ↥C × Ξ ↦ ‖hPair q‖ₑ) = fun q ↦ ENNReal.ofReal (hPair q) := by
        ext q; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
      rw [henorm, lintegral_prod _ hhPair_sm.measurable.ennreal_ofReal.aemeasurable]
      have hinner : ∀ u : ↥C,
          ∫⁻ z, ENNReal.ofReal (hPair (u, z)) ∂Pξ ≤ ENNReal.ofReal (Real.exp 1) := fun u ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hG_exp u.1 u.2)
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hG_lt u.1 u.2)
      calc ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hPair (u, z)) ∂Pξ ∂(P.map Xk)
          ≤ ∫⁻ _ : ↥C, ENNReal.ofReal (Real.exp 1) ∂(P.map Xk) := lintegral_mono hinner
        _ = ENNReal.ofReal (Real.exp 1) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hh_int : Integrable (fun ω ↦ hPair (Xk ω, ξ k ω)) P := by
      rw [← hprod_map, integrable_map_measure hhPair_sm.aestronglyMeasurable
        (hXk_amb.prodMk (hξ k)).aemeasurable] at hhPair_prod_int
      exact hhPair_prod_int
    have hD_sq_eq : (fun ω ↦ Real.exp (D k ω ^ 2 / σc ^ 2)) = fun ω ↦ hPair (Xk ω, ξ k ω) := by
      ext ω; dsimp only [D, hPair, Xk]; congr 2; ring
    have hDk_int : Integrable (D k) P := by
      refine (hh_int.const_mul σc).mono' (hDk_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [D, hPair, Xk]
        rw [Real.norm_eq_abs, show |(gVec Pξ G (xk k ω)).ofLp i - (G (xk k ω) (ξ k ω)).ofLp i| =
          |(G (xk k ω) (ξ k ω)).ofLp i - (gVec Pξ G (xk k ω)).ofLp i| from abs_sub_comm _ _]
        exact abs_le_mul_exp_sq_div hσc _
    have hce_D := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) hXk_meas (hξ k) hindep hdPair_sm hDk_int
    have hDk_zero : P[D k | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [hce_D] with ω hω
      change P[fun ω' ↦ dPair (Xk ω', ξ k ω') | ℱ k] ω = 0
      rw [hω, hξ_ident k]
      have hmem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
      have hGi_int : Integrable (fun z ↦ (G (xk k ω) z).ofLp i) Pξ :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp (hG_int _ hmem)
      dsimp only [dPair, Xk]
      rw [integral_sub (integrable_const _) hGi_int, integral_const, probReal_univ, smul_eq_mul,
        one_mul, ← gVec_ofLp_apply (hG_int _ hmem) i, sub_self]
    have hce_exp := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) hXk_meas (hξ k) hindep hhPair_sm hh_int
    have hDk_lt : P[fun ω ↦ Real.exp (D k ω ^ 2 / σc ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp 1 := by
      rw [hD_sq_eq]
      filter_upwards [hce_exp] with ω hω
      rw [hω, hξ_ident k]
      exact hG_lt (xk k ω) (slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω)
    exact ⟨hDk_meas, hDk_int, hDk_zero, hD_sq_eq ▸ hh_int, hDk_lt⟩
  have hset :
      {ω | ρ * σc / Real.sqrt (K : ℝ) ≤
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (gVec Pξ G (xk k ω)).ofLp i -
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (G (xk k ω) (ξ k ω)).ofLp i} =
      {ω | ρ * σc / Real.sqrt (K : ℝ) ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, D k ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, D, Finset.sum_sub_distrib, mul_sub]
  rw [hset]
  exact ProbabilityTheory.measureReal_inv_mul_sum_range_ge_le_exp_of_lightTail K hK hσc hρ
    (fun k hk ↦ (hkey k hk).1) (fun k hk ↦ (hkey k hk).2.1)
    (fun k hk ↦ (hkey k hk).2.2.1) (fun k hk ↦ (hkey k hk).2.2.2.1)
    (fun k hk ↦ (hkey k hk).2.2.2.2)

end LightTailConcentration

/-! ### Simultaneous high-probability bound on the dual multiplier norms -/

section SimultaneousDualBound

variable {n p : ℕ} {Ξ Ω : Type*}

private lemma slater_eps_le_nu_and_beta0 [MeasurableSpace Ξ] (Pξ : Measure Ξ)
    [IsProbabilityMeasure Pξ] {C : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hG_meas : Measurable (Function.uncurry G))
    {νg κg R ε0 : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hκg : 0 ≤ κg) (hR : 0 ≤ R)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ C)
    (hslater : ∀ j : Fin p, (gVec Pξ G xHat).ofLp j ≤ -ε0) (hp : 0 < p) :
    ε0 ≤ νg ∧ νg ≤ beta0 p νg κg R := by
  let i₀ : Fin p := ⟨0, hp⟩
  have hG_int := integrable_G_of_bdd Pξ hG_meas hG_bdd hxHat
  have hcoord_int : Integrable (fun z ↦ (G xHat z).ofLp i₀) Pξ :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp hG_int
  have hint_le : ∫ _ : Ξ, (-νg) ∂Pξ ≤ ∫ z, (G xHat z).ofLp i₀ ∂Pξ :=
    integral_mono (integrable_const _) hcoord_int fun z ↦
      neg_le_of_abs_le ((abs_ofLp_le_norm _ i₀).trans (hG_bdd xHat hxHat z))
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
    ← gVec_ofLp_apply hG_int i₀] at hint_le
  refine ⟨by linarith [hslater i₀], ?_⟩
  rw [beta0_def]
  linarith [show 0 ≤ Real.sqrt (p : ℝ) * κg * R by positivity]

private lemma inner_gVec_slater_le [MeasurableSpace Ξ] {Pξ : Measure Ξ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {xHat : EuclideanSpace ℝ (Fin n)} {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ j : Fin p, (gVec Pξ G xHat).ofLp j ≤ -ε0)
    {y : EuclideanSpace ℝ (Fin p)} (hy : ∀ j : Fin p, 0 ≤ y.ofLp j) :
    ⟪y, gVec Pξ G xHat⟫_ℝ ≤ -ε0 * ‖y‖ := by
  rw [PiLp.inner_apply]
  have hsum1 : ∑ j : Fin p, (gVec Pξ G xHat).ofLp j * y.ofLp j ≤
      ∑ j : Fin p, (-ε0) * y.ofLp j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hslater j) (hy j)
  rw [← Finset.mul_sum] at hsum1
  have hsum2 : -ε0 * ∑ j : Fin p, y.ofLp j ≤ -ε0 * ‖y‖ := by
    nlinarith [norm_le_sum_ofLp_of_nonneg hy]
  exact (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm])).trans (hsum1.trans hsum2)

private lemma slpmmDual_norm_sq_step_le' {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κf : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (j : Fin p),
      (G x z).ofLp j + ⟪v x z j, y - x⟫_ℝ ≤ (G y z).ofLp j)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    (ξ : ℕ → Ω → Ξ) (j : ℕ) (ω : Ω) :
    ‖slpmmDual C G v0 v σ α x0 ξ (j + 1) ω‖ ^ 2 - ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ ^ 2 ≤
      2 * σ * κf * R + 2 * σ * ⟪slpmmDual C G v0 v σ α x0 ξ j ω, G xHat (ξ j ω)⟫_ℝ +
        σ ^ 2 * νg ^ 2 +
        α * σ * (‖xHat - slpmmPrimal C G v0 v σ α x0 ξ j ω‖ ^ 2 -
          ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ (j + 1) ω‖ ^ 2) := by
  set xj := slpmmPrimal C G v0 v σ α x0 ξ j ω
  set xj1 := slpmmPrimal C G v0 v σ α x0 ξ (j + 1) ω
  set lamj := slpmmDual C G v0 v σ α x0 ξ j ω
  set lamj1 := slpmmDual C G v0 v σ α x0 ξ (j + 1) ω
  have hxj : xj ∈ C := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ j ω
  have hxj1 : xj1 ∈ C := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ (j + 1) ω
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd xj hxj (ξ j ω))
  have hopt := opt_x_step_le hC_ne hC_comp hC_conv hσ hα xj lamj
    (v0 xj (ξ j ω)) (G xj (ξ j ω)) (v xj (ξ j ω)) hxHat
  have hxj1_eq : slpmmStep C σ α xj lamj (v0 xj (ξ j ω)) (G xj (ξ j ω)) (v xj (ξ j ω)) = xj1 :=
    rfl
  have hlamj1_eq : slpmmDualStep σ lamj (G xj (ξ j ω)) (v xj (ξ j ω)) xj xj1 = lamj1 := rfl
  dsimp only at hopt
  rw [hxj1_eq, hlamj1_eq] at hopt
  have hv0_diff : ⟪v0 xj (ξ j ω), xHat - xj⟫_ℝ - ⟪v0 xj (ξ j ω), xj1 - xj⟫_ℝ ≤ κf * R := by
    rw [← inner_sub_right, show (xHat - xj) - (xj1 - xj) = xHat - xj1 by abel]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hv0_bdd xj hxj (ξ j ω)) (hC_diam xHat hxHat xj1 hxj1) (norm_nonneg _) hκf)
  have hmax_sum :
      ∑ i : Fin p,
        (max (lamj.ofLp i + σ * ((G xj (ξ j ω)).ofLp i + ⟪v xj (ξ j ω) i, xHat - xj⟫_ℝ)) 0) ^ 2 ≤
      ‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2 := by
    have h1 :
        ∑ i : Fin p,
          (max (lamj.ofLp i + σ * ((G xj (ξ j ω)).ofLp i + ⟪v xj (ξ j ω) i, xHat - xj⟫_ℝ)) 0) ^ 2 ≤
        ∑ i : Fin p, (lamj.ofLp i + σ * (G xHat (ξ j ω)).ofLp i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set a := lamj.ofLp i + σ * ((G xj (ξ j ω)).ofLp i + ⟪v xj (ξ j ω) i, xHat - xj⟫_ℝ)
      have hab : a ≤ lamj.ofLp i + σ * (G xHat (ξ j ω)).ofLp i := by
        nlinarith [hv_sub xj hxj xHat hxHat (ξ j ω) i]
      rcases le_total a 0 with ha | ha
      · rw [max_eq_right ha, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left ha]; exact pow_le_pow_left₀ ha hab 2
    have h2 : ∑ i : Fin p, (lamj.ofLp i + σ * (G xHat (ξ j ω)).ofLp i) ^ 2 =
        ‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * ‖G xHat (ξ j ω)‖ ^ 2 := by
      have hin : ⟪lamj, G xHat (ξ j ω)⟫_ℝ = ∑ i : Fin p, lamj.ofLp i * (G xHat (ξ j ω)).ofLp i := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [euclidean_norm_sq_eq_sum, euclidean_norm_sq_eq_sum, hin]
      simp only [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ i : Fin p, 2 * lamj.ofLp i * (σ * (G xHat (ξ j ω)).ofLp i)) =
        2 * σ * ∑ i : Fin p, lamj.ofLp i * (G xHat (ξ j ω)).ofLp i by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hG_bdd xHat hxHat (ξ j ω)) 2, sq_nonneg σ]
  have hcomb : (1 / (2 * σ)) * ‖lamj1‖ ^ 2 ≤
      κf * R + (1 / (2 * σ)) * (‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2) +
        (α / 2) * (‖xHat - xj‖ ^ 2 - ‖xHat - xj1‖ ^ 2) := by
    have hpos : 0 ≤ 1 / (2 * σ) := by positivity
    have hprox : 0 ≤ (α / 2) * ‖xj1 - xj‖ ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hmax_sum hpos]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * σ)
  have hsimp_l : 2 * σ * ((1 / (2 * σ)) * ‖lamj1‖ ^ 2) = ‖lamj1‖ ^ 2 := by field_simp [hσ.ne']
  have hsimp_r :
      2 * σ * (κf * R +
        (1 / (2 * σ)) * (‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2) +
        (α / 2) * (‖xHat - xj‖ ^ 2 - ‖xHat - xj1‖ ^ 2)) =
      ‖lamj‖ ^ 2 + 2 * σ * κf * R + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2 +
        α * σ * (‖xHat - xj‖ ^ 2 - ‖xHat - xj1‖ ^ 2) := by
    field_simp [hσ.ne']; ring
  linarith

private lemma kappa3_lower_bound {p : ℕ} {νg κg ε0 R : ℝ}
    (hε0 : 0 < ε0) (hεν : ε0 ≤ νg) (hκg : 0 ≤ κg) (hR : 0 ≤ R) :
    2 * beta0 p νg κg R + ε0 / 2 + (136 / 5) * ((beta0 p νg κg R) ^ 2 / ε0) ≤
      kappa3 p νg κg ε0 R := by
  set β0 := beta0 p νg κg R
  have hβ0_ge : ε0 ≤ β0 := by
    dsimp only [β0]; rw [beta0_def]
    linarith [show 0 ≤ Real.sqrt (p : ℝ) * κg * R by positivity]
  have hlog_ge : (17 / 5 : ℝ) < Real.log (32 * β0 ^ 2 / ε0 ^ 2) := by
    refine log_thirty_two_gt.trans_le (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hε0.le hβ0_ge 2]
  rw [kappa3_def]
  have hm := mul_le_mul_of_nonneg_left hlog_ge.le (by positivity : 0 ≤ 8 * β0 ^ 2 / ε0)
  linarith [show (8 * β0 ^ 2 / ε0) * (17 / 5 : ℝ) = (136 / 5) * (β0 ^ 2 / ε0) by ring]

private noncomputable def dualThetaStar (p K : ℕ) (νg κf κg ε0 R : ℝ) : ℝ :=
  kappa0 κf ε0 R + kappa1 ε0 R + kappa2 p νg κg ε0 R / Real.sqrt (K : ℝ) + kappa3 p νg κg ε0 R

private noncomputable def dualM1 (p K : ℕ) (νg κf κg ε0 R ρ : ℝ) : ℝ :=
  kappa0 κf ε0 R + kappa1 ε0 R + kappa2 p νg κg ε0 R / Real.sqrt (K : ℝ) +
    2 * kappa3 p νg κg ε0 R + (16 * beta0 p νg κg R / ε0) * (ρ + Real.log ((K : ℝ) + 1))

private noncomputable def dualThetaMid (p K : ℕ) (νg κf κg ε0 R ρ : ℝ) : ℝ :=
  (dualThetaStar p K νg κf κg ε0 R + dualM1 p K νg κf κg ε0 R ρ) / 2

private noncomputable def dualCrossingD2 (p K : ℕ) (νg κf κg ε0 R ρ : ℝ) : ℝ :=
  2 * (1 / Real.sqrt (K : ℝ)) * ε0 * dualThetaMid p K νg κf κg ε0 R ρ -
    2 * (1 / Real.sqrt (K : ℝ)) * κf * R - (1 / Real.sqrt (K : ℝ)) ^ 2 * νg ^ 2

private noncomputable def dualCrossingB (p K τ : ℕ) (νg κf κg ε0 R ρ : ℝ) : ℝ :=
  (dualM1 p K νg κf κg ε0 R ρ) ^ 2 -
    (dualThetaMid p K νg κf κg ε0 R ρ + (1 / Real.sqrt (K : ℝ)) * beta0 p νg κg R) ^ 2 - R ^ 2 +
    (τ : ℝ) * dualCrossingD2 p K νg κf κg ε0 R ρ

private lemma four_mul_le_add_sq (x y : ℝ) : 4 * x * y ≤ (x + y) ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma dual_crossing_constants_pos {p K : ℕ} {νg κf κg ε0 R ρ : ℝ}
    (hK : 1 ≤ K) (hε0 : 0 < ε0) (hεν : ε0 ≤ νg) (hκf : 0 ≤ κf) (hκg : 0 ≤ κg)
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    0 < dualThetaMid p K νg κf κg ε0 R ρ ∧
      dualThetaMid p K νg κf κg ε0 R ρ + beta0 p νg κg R / Real.sqrt (K : ℝ) <
        dualM1 p K νg κf κg ε0 R ρ ∧
      0 < dualM1 p K νg κf κg ε0 R ρ := by
  set β0 := beta0 p νg κg R with hβ0_eq
  set sK := Real.sqrt (K : ℝ) with hsK_eq
  set U := (16 * β0 / ε0) * (ρ + Real.log ((K : ℝ) + 1))
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hsK1 : 1 ≤ sK := by rw [hsK_eq]; simpa using Real.sqrt_le_sqrt hK1
  have hβ0_ge : ε0 ≤ β0 := by
    rw [hβ0_eq, beta0_def]; linarith [show 0 ≤ Real.sqrt (p : ℝ) * κg * R by positivity]
  have hβ0_pos : 0 < β0 := hε0.trans_le hβ0_ge
  have hk3 := kappa3_lower_bound (p := p) hε0 hεν hκg hR
  rw [← hβ0_eq] at hk3
  have hk0_nn : 0 ≤ kappa0 κf ε0 R := by rw [kappa0_def]; positivity
  have hk1_nn : 0 ≤ kappa1 ε0 R := by rw [kappa1_def]; positivity
  have hdiv_le : β0 / sK ≤ β0 := div_le_self hβ0_pos.le hsK1
  have hk2_div : -β0 ≤ kappa2 p νg κg ε0 R / sK := by
    rw [kappa2_def, ← hβ0_eq, sub_div]
    linarith [show 0 ≤ (νg ^ 2 / ε0) / sK by positivity]
  have hU_nn : 0 ≤ U :=
    mul_nonneg (by positivity) (add_nonneg hρ (Real.log_nonneg (by linarith)))
  have hβ2_nn : 0 ≤ β0 ^ 2 / ε0 := by positivity
  have hθStar_pos : 0 < dualThetaStar p K νg κf κg ε0 R := by
    rw [dualThetaStar, ← hsK_eq]; linarith
  have hM1_sub :
      dualM1 p K νg κf κg ε0 R ρ - dualThetaStar p K νg κf κg ε0 R =
        kappa3 p νg κg ε0 R + U := by
    dsimp only [dualM1, dualThetaStar, U, β0]; ring
  have hMid_eq :
      dualThetaMid p K νg κf κg ε0 R ρ =
        dualThetaStar p K νg κf κg ε0 R + (kappa3 p νg κg ε0 R + U) / 2 := by
    rw [dualThetaMid]; linarith
  exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def dualCrossingH (p K : ℕ) (νg κg ε0 R ρ : ℝ) : ℝ :=
  (kappa3 p νg κg ε0 R + (16 * beta0 p νg κg R / ε0) * (ρ + Real.log ((K : ℝ) + 1))) / 2 -
    beta0 p νg κg R / Real.sqrt (K : ℝ)

private lemma dual_crossing_B_sq_ge {p K τ : ℕ} {νg κf κg ε0 R ρ : ℝ}
    (hK : 1 ≤ K) (hτ : 1 ≤ τ) (hε0 : 0 < ε0) (hεν : ε0 ≤ νg)
    (hκf : 0 ≤ κf) (hκg : 0 ≤ κg) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    (68 / 5) * (beta0 p νg κg R) ^ 2 ≤ ε0 * dualCrossingH p K νg κg ε0 R ρ ∧
      0 < dualCrossingH p K νg κg ε0 R ρ ∧
      0 < dualCrossingB p K τ νg κf κg ε0 R ρ ∧
      4 * (τ : ℝ) * ε0 * dualCrossingH p K νg κg ε0 R ρ *
          (dualM1 p K νg κf κg ε0 R ρ) ^ 2 / Real.sqrt (K : ℝ) ≤
        (dualCrossingB p K τ νg κf κg ε0 R ρ) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hsK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsK1 : 1 ≤ Real.sqrt (K : ℝ) := by simpa using Real.sqrt_le_sqrt hK1
  have hk3_ge := kappa3_lower_bound (p := p) hε0 hεν hκg hR
  obtain ⟨_, _, hM1_pos⟩ := dual_crossing_constants_pos (p := p) hK hε0 hεν hκf hκg hR hρ
  have hβ0_ge : ε0 ≤ beta0 p νg κg R := by
    rw [beta0_def]; linarith [show 0 ≤ Real.sqrt (p : ℝ) * κg * R by positivity]
  have hMid_diff : dualThetaMid p K νg κf κg ε0 R ρ - dualThetaStar p K νg κf κg ε0 R =
      (kappa3 p νg κg ε0 R + (16 * beta0 p νg κg R / ε0) * (ρ + Real.log ((K : ℝ) + 1))) / 2 := by
    simp only [dualThetaMid, dualM1, dualThetaStar]; ring
  have hM1_A : dualM1 p K νg κf κg ε0 R ρ =
      (dualThetaMid p K νg κf κg ε0 R ρ + (1 / Real.sqrt (K : ℝ)) * beta0 p νg κg R) +
        dualCrossingH p K νg κg ε0 R ρ := by
    simp only [dualM1, dualThetaMid, dualThetaStar, dualCrossingH]; ring
  have hD2_id : dualCrossingD2 p K νg κf κg ε0 R ρ * Real.sqrt (K : ℝ) -
      ε0 * dualM1 p K νg κf κg ε0 R ρ =
      R ^ 2 + ε0 * (kappa3 p νg κg ε0 R - beta0 p νg κg R / Real.sqrt (K : ℝ)) := by
    simp only [dualCrossingD2, dualThetaMid, dualThetaStar, dualM1,
      kappa0_def, kappa1_def, kappa2_def]
    field_simp [hε0.ne', hsK_pos.ne']; ring
  have hθ_ge : R ^ 2 / ε0 ≤
      dualThetaStar p K νg κf κg ε0 R + beta0 p νg κg R / Real.sqrt (K : ℝ) := by
    have hk0_nn : 0 ≤ kappa0 κf ε0 R := by rw [kappa0_def]; positivity
    have hβ2_nn : 0 ≤ (beta0 p νg κg R) ^ 2 / ε0 := by
      have : 0 < beta0 p νg κg R := hε0.trans_le hβ0_ge; positivity
    rw [dualThetaStar, kappa1_def, kappa2_def]
    linarith [show (νg ^ 2 / ε0 - beta0 p νg κg R) / Real.sqrt (K : ℝ) +
        beta0 p νg κg R / Real.sqrt (K : ℝ) = (νg ^ 2 / ε0) / Real.sqrt (K : ℝ) by ring,
      show 0 ≤ (νg ^ 2 / ε0) / Real.sqrt (K : ℝ) by positivity]
  have hB_def : dualCrossingB p K τ νg κf κg ε0 R ρ = ((dualM1 p K νg κf κg ε0 R ρ) ^ 2 -
      (dualThetaMid p K νg κf κg ε0 R ρ + (1 / Real.sqrt (K : ℝ)) * beta0 p νg κg R) ^ 2 - R ^ 2) +
      (τ : ℝ) * dualCrossingD2 p K νg κf κg ε0 R ρ := rfl
  have hH_def : dualCrossingH p K νg κg ε0 R ρ = (kappa3 p νg κg ε0 R +
      (16 * beta0 p νg κg R / ε0) * (ρ + Real.log ((K : ℝ) + 1))) / 2 -
      beta0 p νg κg R / Real.sqrt (K : ℝ) := rfl
  generalize dualCrossingB p K τ νg κf κg ε0 R ρ = B at hB_def ⊢
  generalize dualCrossingD2 p K νg κf κg ε0 R ρ = D2 at hB_def hD2_id
  generalize dualCrossingH p K νg κg ε0 R ρ = H at hM1_A hH_def ⊢
  generalize dualThetaMid p K νg κf κg ε0 R ρ = θMid at hMid_diff hM1_A hB_def
  generalize dualThetaStar p K νg κf κg ε0 R = θStar at hMid_diff hθ_ge
  generalize dualM1 p K νg κf κg ε0 R ρ = M1 at hM1_pos hM1_A hD2_id hB_def ⊢
  generalize Real.sqrt (K : ℝ) = sK at hsK_pos hsK1 hM1_A hD2_id hθ_ge hB_def hH_def ⊢
  generalize beta0 p νg κg R = β0 at hk3_ge hMid_diff hM1_A hD2_id hθ_ge hB_def hH_def hβ0_ge ⊢
  generalize kappa3 p νg κg ε0 R = k3 at hk3_ge hMid_diff hD2_id hH_def
  have hβ0_pos : 0 < β0 := hε0.trans_le hβ0_ge
  have hdiv_le : β0 / sK ≤ β0 := div_le_self hβ0_pos.le hsK1
  have hU_nn : 0 ≤ (16 * β0 / ε0) * (ρ + Real.log ((K : ℝ) + 1)) :=
    mul_nonneg (by positivity) (add_nonneg hρ (Real.log_nonneg (by linarith)))
  have hH_ge : (68 / 5) * (β0 ^ 2 / ε0) ≤ H := by linarith
  have hεH_ge : (68 / 5) * β0 ^ 2 ≤ ε0 * H := by
    linarith [mul_le_mul_of_nonneg_left hH_ge hε0.le,
      show ε0 * ((68 / 5) * (β0 ^ 2 / ε0)) = (68 / 5) * β0 ^ 2 by field_simp [hε0.ne']]
  have hH_ge_ε0 : ε0 ≤ H := (mul_le_mul_iff_right₀ hε0).mp
    (by linarith [pow_le_pow_left₀ hε0.le hβ0_ge 2, sq ε0, sq_nonneg β0])
  have hH_pos : 0 < H := hε0.trans_le hH_ge_ε0
  have hA_ge : R ^ 2 / ε0 ≤ θMid + (1 / sK) * β0 := by
    have hMid_ge : θStar ≤ θMid := by linarith [show 0 ≤ β0 ^ 2 / ε0 by positivity]
    linarith [show (1 / sK) * β0 = β0 / sK by ring]
  obtain ⟨D1, hD1_eq⟩ : ∃ D1 : ℝ, D1 = M1 ^ 2 - (θMid + (1 / sK) * β0) ^ 2 - R ^ 2 := ⟨_, rfl⟩
  rw [← hD1_eq] at hB_def
  have hD1_ge : H * M1 ≤ D1 := by
    have hHA : R ^ 2 ≤ H * (θMid + (1 / sK) * β0) := by
      linarith [mul_le_mul hH_ge_ε0 hA_ge (by positivity) hH_pos.le,
        show ε0 * (R ^ 2 / ε0) = R ^ 2 by field_simp [hε0.ne']]
    linarith [show D1 = H * M1 + (H * (θMid + (1 / sK) * β0) - R ^ 2) by rw [hD1_eq, hM1_A]; ring]
  have hD2_ge : ε0 * M1 / sK ≤ D2 := by
    rw [div_le_iff₀ hsK_pos]
    have hdiff : 0 ≤ k3 - β0 / sK := by linarith [show 0 ≤ β0 ^ 2 / ε0 by positivity]
    linarith [hD2_id, mul_nonneg hε0.le hdiff, sq_nonneg R]
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := by
    have h1 : 0 < D1 := (mul_pos hH_pos hM1_pos).trans_le hD1_ge
    have h2 : 0 < D2 := (div_pos (mul_pos hε0 hM1_pos) hsK_pos).trans_le hD2_ge
    rw [hB_def]; positivity
  have hB_sq : 4 * (τ : ℝ) * ε0 * H * M1 ^ 2 / sK ≤ B ^ 2 := by
    have hamgm : 4 * D1 * ((τ : ℝ) * D2) ≤ B ^ 2 := by
      rw [hB_def]; exact four_mul_le_add_sq D1 ((τ : ℝ) * D2)
    have h1 : (H * M1) * (ε0 * M1 / sK) ≤ D1 * D2 :=
      mul_le_mul hD1_ge hD2_ge (by positivity) ((mul_pos hH_pos hM1_pos).le.trans hD1_ge)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (τ : ℝ))
    exact (le_of_eq (by ring)).trans (h2.trans ((le_of_eq (by ring)).trans hamgm))
  exact ⟨hεH_ge, hH_pos, hB_pos, hB_sq⟩

private lemma dual_crossing_max_ge {p K τ : ℕ} {νg κg ε0 R σc ρ H M1 B : ℝ}
    (hp : 0 < p) (hK : 1 ≤ K) (hτ : 1 ≤ τ) (hε0 : 0 < ε0) (hνg : 0 < νg)
    (hσc : 0 < σc) (hρ1 : 1 < ρ) (hM1_pos : 0 < M1) (hH_pos : 0 < H)
    (hσc_bd : σc * ρ ≤ κg * R * Real.sqrt (K : ℝ))
    (hεH_ge : (68 / 5) * (beta0 p νg κg R) ^ 2 ≤ ε0 * H)
    (hB_sq : 4 * (τ : ℝ) * ε0 * H * M1 ^ 2 / Real.sqrt (K : ℝ) ≤ B ^ 2) :
    ρ + 2 * Real.log ((K : ℝ) + 1) ≤
      max (B ^ 2 / (2 * (τ : ℝ) * (4 * (1 / Real.sqrt (K : ℝ)) * M1 * νg) ^ 2))
        (B ^ 2 / (3 * (τ : ℝ) *
          (2 * (1 / Real.sqrt (K : ℝ)) * M1 * Real.sqrt (p : ℝ) * σc) ^ 2)) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hsK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsp_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hκgR_pos : 0 < κg * R :=
    (mul_pos_iff_of_pos_right hsK_pos).mp ((mul_pos hσc (by linarith)).trans_le hσc_bd)
  have hlog_le := two_mul_log_add_one_le hK
  rw [beta0_def, mul_assoc (Real.sqrt (p : ℝ)) κg R] at hεH_ge
  obtain ⟨b, hb_eq⟩ : ∃ b : ℝ, b = Real.sqrt (p : ℝ) * (κg * R) := ⟨_, rfl⟩
  rw [← hb_eq] at hεH_ge
  have hb_pos : 0 < b := hb_eq ▸ mul_pos hsp_pos hκgR_pos
  generalize Real.sqrt (K : ℝ) = sK at hsK_pos hσc_bd hB_sq hlog_le ⊢
  obtain ⟨E1, hE1_eq⟩ :
      ∃ E1 : ℝ, E1 = B ^ 2 / (2 * (τ : ℝ) * (4 * (1 / sK) * M1 * νg) ^ 2) := ⟨_, rfl⟩
  obtain ⟨E2, hE2_eq⟩ :
      ∃ E2 : ℝ, E2 = B ^ 2 / (3 * (τ : ℝ) * (2 * (1 / sK) * M1 * Real.sqrt (p : ℝ) * σc) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hE1_eq, ← hE2_eq]
  have hE1_lo : ε0 * H * sK / (8 * νg ^ 2) ≤ E1 := by
    rw [hE1_eq]
    calc ε0 * H * sK / (8 * νg ^ 2) = (4 * (τ : ℝ) * ε0 * H * M1 ^ 2 / sK) /
            (2 * (τ : ℝ) * (4 * (1 / sK) * M1 * νg) ^ 2) := by
          field_simp [hτ_pos.ne', hsK_pos.ne', hM1_pos.ne', hνg.ne']; ring
      _ ≤ B ^ 2 / (2 * (τ : ℝ) * (4 * (1 / sK) * M1 * νg) ^ 2) :=
          div_le_div_of_nonneg_right hB_sq (by positivity)
  have hE1_sqrt : (17 / 10) * sK ≤ E1 := by
    refine le_trans ?_ hE1_lo
    have hsq : νg ^ 2 ≤ (νg + b) ^ 2 := pow_le_pow_left₀ hνg.le (by linarith) 2
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show (68 / 5) * νg ^ 2 ≤ ε0 * H by linarith) hsK_pos.le,
      show (17 / 10) * sK * (8 * νg ^ 2) = (68 / 5) * νg ^ 2 * sK by ring]
  have hE2_lo : ε0 * H * sK / (3 * (p : ℝ) * σc ^ 2) ≤ E2 := by
    rw [hE2_eq]
    calc ε0 * H * sK / (3 * (p : ℝ) * σc ^ 2) = (4 * (τ : ℝ) * ε0 * H * M1 ^ 2 / sK) /
            (3 * (τ : ℝ) * (2 * (1 / sK) * M1 * Real.sqrt (p : ℝ) * σc) ^ 2) := by
          field_simp [hτ_pos.ne', hsK_pos.ne', hM1_pos.ne', hp_pos.ne', hσc.ne', hsp_pos.ne']
          rw [hsp_sq]; ring
      _ ≤ B ^ 2 / (3 * (τ : ℝ) * (2 * (1 / sK) * M1 * Real.sqrt (p : ℝ) * σc) ^ 2) :=
          div_le_div_of_nonneg_right hB_sq (by positivity)
  have hE2_rho : ε0 * H * ρ ^ 2 / (3 * b ^ 2 * sK) ≤ E2 := by
    refine le_trans ?_ hE2_lo
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb_sq : b ^ 2 = (p : ℝ) * (κg * R) ^ 2 := by rw [hb_eq, mul_pow, hsp_sq]
    have hsq_bd := pow_le_pow_left₀ (by positivity) hσc_bd 2
    calc ε0 * H * ρ ^ 2 * (3 * (p : ℝ) * σc ^ 2)
        = (3 * (p : ℝ) * ε0 * H) * (σc * ρ) ^ 2 := by ring
      _ ≤ (3 * (p : ℝ) * ε0 * H) * (κg * R * sK) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_bd (by positivity)
      _ = ε0 * H * sK * (3 * ((p : ℝ) * (κg * R) ^ 2) * sK) := by ring
      _ = ε0 * H * sK * (3 * b ^ 2 * sK) := by rw [hb_sq]
  have hmax_rho : 11 * ρ ≤ max E1 E2 := by
    have hεH_ab : (272 / 5) * (νg * b) ≤ ε0 * H := by linarith [four_mul_le_add_sq νg b]
    have hE1_nn : 0 ≤ E1 := (by positivity : 0 ≤ (17 / 10) * sK).trans hE1_sqrt
    have hE2_nn : 0 ≤ E2 :=
      (by positivity : 0 ≤ ε0 * H * sK / (3 * (p : ℝ) * σc ^ 2)).trans hE2_lo
    have hprod_ge : (11 * ρ) ^ 2 ≤ E1 * E2 := by
      refine le_trans ?_ (mul_le_mul hE1_lo hE2_rho (by positivity) hE1_nn)
      rw [show (ε0 * H * sK / (8 * νg ^ 2)) * (ε0 * H * ρ ^ 2 / (3 * b ^ 2 * sK)) =
          ((ε0 * H) ^ 2 / (24 * (νg * b) ^ 2)) * ρ ^ 2 by
        field_simp [hνg.ne', hb_pos.ne', hsK_pos.ne']; ring]
      have hdiv_ge : (121 : ℝ) ≤ (ε0 * H) ^ 2 / (24 * (νg * b) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        refine (calc 121 * (24 * (νg * b) ^ 2) = 2904 * (νg * b) ^ 2 := by ring
          _ ≤ (73984 / 25) * (νg * b) ^ 2 :=
              mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (νg * b))
          _ = ((272 / 5) * (νg * b)) ^ 2 := by ring).trans
            (pow_le_pow_left₀ (by positivity) hεH_ab 2)
      calc (11 * ρ) ^ 2 = 121 * ρ ^ 2 := by ring
        _ ≤ ((ε0 * H) ^ 2 / (24 * (νg * b) ^ 2)) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ρ)
    have hmax_sq : E1 * E2 ≤ (max E1 E2) ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_max_left E1 E2) (le_max_right E1 E2) hE2_nn
        (hE1_nn.trans (le_max_left E1 E2))
    have hmax_nn : 0 ≤ max E1 E2 := hE1_nn.trans (le_max_left E1 E2)
    by_contra! hlt
    linarith [pow_lt_pow_left₀ hlt hmax_nn two_ne_zero, hprod_ge.trans hmax_sq]
  have h1 : (17 / 10) * sK ≤ max E1 E2 := hE1_sqrt.trans (le_max_left E1 E2)
  linarith

private lemma measureReal_sum_Ico_ge_le_exp_neg_max [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hG_meas : Measurable (Function.uncurry G))
    {νg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    {σ : ℝ} (hσ : 0 < σ)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σc : ℝ} (hσc : 0 < σc) (hp : 0 < p) (hνg : 0 < νg)
    (hG_lt : ∀ j : Fin p,
      ∫ z, Real.exp (((G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j) ^ 2 / σc ^ 2) ∂Pξ ≤ Real.exp 1)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {M1 B : ℝ}
    (hw_meas : ∀ l, Measurable[prefixFiltration ξ hξ l] (w l))
    (hw_bdd : ∀ l ω, ‖w l ω‖ ≤ 2 * σ * M1)
    (hM1 : 0 < M1) (hB : 0 < B) (t : ℕ) {τ : ℕ} (hτ : 1 ≤ τ) :
    let D : ℕ → Ω → ℝ := fun l ω ↦ ⟪w l ω, G xHat (ξ l ω) - gVec Pξ G xHat⟫_ℝ
    let c : ℝ := 4 * σ * M1 * νg
    let σD : ℝ := 2 * σ * M1 * Real.sqrt (p : ℝ) * σc
    P.real {ω | B ≤ ∑ l ∈ Finset.Ico t (t + τ), D l ω} ≤
      Real.exp (-max (B ^ 2 / (2 * (τ : ℝ) * c ^ 2)) (B ^ 2 / (3 * (τ : ℝ) * σD ^ 2))) := by
  intro D c σD
  have hPξ_prob : IsProbabilityMeasure Pξ := isProbabilityMeasure_of_map (hξ 0) (hξ_ident 0)
  let ℱ := prefixFiltration ξ hξ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hσD_pos : 0 < σD := by
    have : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    dsimp only [σD]; positivity
  have hGxHat_meas : Measurable (G xHat) := hG_meas.comp (measurable_const.prodMk measurable_id)
  let f₁ : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun q ↦ ⟪q.1, G xHat q.2 - gVec Pξ G xHat⟫_ℝ
  have hf₁_meas : StronglyMeasurable f₁ :=
    (continuous_inner.measurable.comp
      (measurable_fst.prodMk ((hGxHat_meas.sub measurable_const).comp
        measurable_snd))).stronglyMeasurable
  let f₂ : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun q ↦ Real.exp (f₁ q ^ 2 / σD ^ 2)
  have hf₂_meas : StronglyMeasurable f₂ :=
    (Real.continuous_exp.measurable.comp
      ((hf₁_meas.measurable.pow_const 2).div_const (σD ^ 2))).stronglyMeasurable
  have hD_meas : ∀ l, StronglyMeasurable[ℱ (l + 1)] (D l) := fun l ↦
    (hf₁_meas.measurable.comp (((hw_meas l).mono (ℱ.mono (Nat.le_succ l)) le_rfl).prodMk
      (measurable_prefixFiltration_succ ξ hξ l))).stronglyMeasurable
  have hD_bdd : ∀ l ω, |D l ω| ≤ c := fun l ω ↦ by
    have hu_le : ‖G xHat (ξ l ω) - gVec Pξ G xHat‖ ≤ 2 * νg :=
      (norm_sub_le _ _).trans
        (by linarith [hG_bdd xHat hxHat (ξ l ω), norm_gVec_le Pξ hG_bdd hxHat])
    calc |D l ω|
        ≤ ‖w l ω‖ * ‖G xHat (ξ l ω) - gVec Pξ G xHat‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * σ * M1) * (2 * νg) :=
          mul_le_mul (hw_bdd l ω) hu_le (norm_nonneg _) (by positivity)
      _ = c := by dsimp only [c]; ring
  have hD_int : ∀ l, Integrable (D l) P := fun l ↦
    Integrable.of_bound ((hD_meas l).mono (ℱ.le (l + 1))).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hD_bdd l ω)
  have hD_exp : ∀ l, Integrable (fun ω ↦ Real.exp (D l ω ^ 2 / σD ^ 2)) P := fun l ↦ by
    have hm : Measurable (fun ω ↦ Real.exp (D l ω ^ 2 / σD ^ 2)) :=
      Real.continuous_exp.measurable.comp
        ((((hD_meas l).mono (ℱ.le (l + 1))).measurable.pow_const 2).div_const (σD ^ 2))
    refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
      (Real.exp (c ^ 2 / σD ^ 2)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σD))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd l ω) 2
  have hD_zero : ∀ l, P[D l | ℱ l] =ᵐ[P] 0 := fun l ↦ by
    filter_upwards [condExp_comp_xi_ae_eq hξ hξ_indep hξ_ident l (hw_meas l)
      hf₁_meas (hD_int l)] with ω hω
    rw [hω]
    have hG_int := integrable_G_of_bdd Pξ hG_meas hG_bdd hxHat
    have hu_int : Integrable (fun z ↦ G xHat z - gVec Pξ G xHat) Pξ :=
      hG_int.sub (integrable_const _)
    let clm : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ (w l ω)
    have hcomm : ∫ z, ⟪w l ω, G xHat z - gVec Pξ G xHat⟫_ℝ ∂Pξ =
        ⟪w l ω, ∫ z, (G xHat z - gVec Pξ G xHat) ∂Pξ⟫_ℝ := by
      simpa [clm] using clm.integral_comp_comm hu_int
    change ∫ z, ⟪w l ω, G xHat z - gVec Pξ G xHat⟫_ℝ ∂Pξ = 0
    rw [hcomm, integral_sub hG_int (integrable_const _), integral_const, probReal_univ,
      one_smul, ← gVec_def, sub_self, inner_zero_right]
  have hD_lt : ∀ l,
      P[fun ω ↦ Real.exp (D l ω ^ 2 / σD ^ 2) | ℱ l] ≤ᵐ[P] fun _ ↦ Real.exp 1 := fun l ↦ by
    filter_upwards [condExp_comp_xi_ae_eq hξ hξ_indep hξ_ident l (hw_meas l)
      hf₂_meas (hD_exp l)] with ω hω
    rw [hω]
    have hpt : ∀ z : Ξ, f₂ (w l ω, z) ≤
        (p : ℝ)⁻¹ * ∑ j : Fin p,
          Real.exp (((G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j) ^ 2 / σc ^ 2) := fun z ↦ by
      set u : EuclideanSpace ℝ (Fin p) := G xHat z - gVec Pξ G xHat
      have hcs : (⟪w l ω, u⟫_ℝ) ^ 2 ≤ (2 * σ * M1) ^ 2 * ‖u‖ ^ 2 := by
        have habs : |⟪w l ω, u⟫_ℝ| ≤ (2 * σ * M1) * ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hw_bdd l ω) (norm_nonneg u))
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
      have hdiv : (⟪w l ω, u⟫_ℝ) ^ 2 / σD ^ 2 ≤
          ∑ j : Fin p, (p : ℝ)⁻¹ • ((u.ofLp j) ^ 2 / σc ^ 2) := by
        refine (div_le_div_of_nonneg_right hcs (sq_nonneg σD)).trans_eq ?_
        rw [euclidean_norm_sq_eq_sum]
        have hsp_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
        have hden : σD ^ 2 = (2 * σ * M1) ^ 2 * ((p : ℝ) * σc ^ 2) := by
          dsimp only [σD]
          calc (2 * σ * M1 * Real.sqrt (p : ℝ) * σc) ^ 2
              = (2 * σ * M1) ^ 2 * ((Real.sqrt (p : ℝ)) ^ 2 * σc ^ 2) := by ring
            _ = (2 * σ * M1) ^ 2 * ((p : ℝ) * σc ^ 2) := by rw [hsp_sq]
        rw [hden, mul_div_mul_left _ _ (pow_ne_zero 2 (by positivity)), div_eq_inv_mul,
          mul_inv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm]
      have hjensen := convexOn_exp.map_sum_le
        (t := Finset.univ) (w := fun _ : Fin p ↦ (p : ℝ)⁻¹)
        (p := fun j : Fin p ↦ (u.ofLp j) ^ 2 / σc ^ 2)
        (fun _ _ ↦ by positivity) (by simp [hp_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
      exact (Real.exp_le_exp.mpr hdiv).trans (hjensen.trans_eq (by
        simp only [smul_eq_mul, ← Finset.mul_sum, u, WithLp.ofLp_sub, Pi.sub_apply]))
    have hterm_int : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        Integrable (fun z ↦
          Real.exp (((G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j) ^ 2 / σc ^ 2)) Pξ :=
      fun j _ ↦ by
        have hm : Measurable fun z ↦
            Real.exp (((G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j) ^ 2 / σc ^ 2) :=
          Real.continuous_exp.measurable.comp
            ((((PiLp.continuous_apply 2 _ j).measurable.comp hGxHat_meas |>.sub
              measurable_const).pow_const 2).div_const (σc ^ 2))
        refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
          (Real.exp ((2 * νg) ^ 2 / σc ^ 2)) (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σc))
        have hbs : |(G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j| ≤ 2 * νg :=
          (abs_sub _ _).trans (by
            linarith [(abs_ofLp_le_norm _ j).trans (hG_bdd xHat hxHat z),
              (abs_ofLp_le_norm _ j).trans (norm_gVec_le Pξ hG_bdd hxHat)])
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbs 2
    obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum Pξ Finset.univ hterm_int
    have hf₂_z_int : Integrable (fun z ↦ f₂ (w l ω, z)) Pξ :=
      (hsum_int.const_mul (p : ℝ)⁻¹).mono'
        (hf₂_meas.measurable.comp
          (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt z)
    calc ∫ z, f₂ (w l ω, z) ∂Pξ
        ≤ ∫ z, (p : ℝ)⁻¹ * ∑ j : Fin p,
            Real.exp (((G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j) ^ 2 / σc ^ 2) ∂Pξ :=
          integral_mono hf₂_z_int (hsum_int.const_mul (p : ℝ)⁻¹) hpt
      _ = (p : ℝ)⁻¹ * ∑ j : Fin p,
            ∫ z, Real.exp (((G xHat z).ofLp j - (gVec Pξ G xHat).ofLp j) ^ 2 / σc ^ 2) ∂Pξ := by
          rw [integral_const_mul, hsum_eq]
      _ ≤ (p : ℝ)⁻¹ * ∑ _j : Fin p, Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hG_lt j) (by positivity)
      _ = Real.exp 1 := by simp [hp_pos.ne']
  set S : Ω → ℝ := fun ω ↦ ∑ l ∈ Finset.Ico t (t + τ), D l ω
  have hS_meas : AEStronglyMeasurable S P :=
    ((Finset.stronglyMeasurable_fun_sum _ fun l hl ↦
      (hD_meas l).mono (ℱ.mono (by rw [Finset.mem_Ico] at hl; omega))).mono
      (ℱ.le (t + τ))).aestronglyMeasurable
  have hS_bdd : ∀ ω, |S ω| ≤ (τ : ℝ) * c := fun ω ↦ by
    calc |∑ l ∈ Finset.Ico t (t + τ), D l ω|
        ≤ ∑ l ∈ Finset.Ico t (t + τ), |D l ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Ico t (t + τ), c := Finset.sum_le_sum fun l _ ↦ hD_bdd l ω
      _ = (τ : ℝ) * c := by simp
  have hbd1 : P.real {ω | B ≤ S ω} ≤ Real.exp (-(B ^ 2 / (2 * (τ : ℝ) * c ^ 2))) := by
    have h := measureReal_ge_le_exp_of_mgf hS_meas hS_bdd hB (by norm_num : (0 : ℝ) < 1 / 2)
      (mul_pos hτ_pos (pow_pos hc_pos 2)) fun r _ ↦ by
        have hce := ProbabilityTheory.condExp_exp_mul_sum_Ico_le_of_martingale_diff
          (P := P) (ℱ := ℱ) (D := D) (c := fun _ ↦ c) r t τ
          (fun _ _ ↦ hc_pos.le) (fun l _ ↦ hD_meas l)
          (fun l _ ↦ Filter.Eventually.of_forall (hD_bdd l)) (fun l _ ↦ hD_zero l)
        rw [← integral_condExp (ℱ.le t)]
        refine (integral_mono_ae integrable_condExp (integrable_const _) hce).trans_eq ?_
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Finset.sum_const,
          Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        congr 1; ring
    exact h.trans_eq (by congr 2; ring)
  have hbd2 : P.real {ω | B ≤ S ω} ≤ Real.exp (-(B ^ 2 / (3 * (τ : ℝ) * σD ^ 2))) := by
    have h := measureReal_ge_le_exp_of_mgf hS_meas hS_bdd hB (by norm_num : (0 : ℝ) < 3 / 4)
      (mul_pos hτ_pos (pow_pos hσD_pos 2)) fun r _ ↦ by
        have hlt := ProbabilityTheory.integral_exp_mul_sum_Ico_le_of_lightTail
          (P := P) (ℱ := ℱ) (D := D) (σ := fun _ ↦ σD) r t τ
          (fun _ _ ↦ hσD_pos) (fun l _ ↦ hD_meas l) (fun l _ ↦ hD_int l)
          (fun l _ ↦ hD_zero l) (fun l _ ↦ hD_exp l) (fun l _ ↦ hD_lt l)
        exact hlt.trans_eq (by simp)
    exact h.trans_eq (by congr 2; ring)
  rcases le_total (B ^ 2 / (2 * (τ : ℝ) * c ^ 2)) (B ^ 2 / (3 * (τ : ℝ) * σD ^ 2)) with hle | hle
  · rw [max_eq_right hle]; exact hbd2
  · rw [max_eq_left hle]; exact hbd1

/-- Simultaneous high-probability bound `P{∃ k ≤ K, M₁ ≤ ‖λ^k‖} ≤ exp(-ρ)` in the active
non-trivial constraint regime (`1 < ρ` and `σ_c ρ ≤ κ_g R √K`). -/
theorem measureReal_exists_le_norm_slpmmDual_ge_le [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ j : Fin p, Measurable (Function.uncurry fun x z ↦ v x z j))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (j : Fin p), ‖v x z j‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (j : Fin p),
      (G x z).ofLp j + ⟪v x z j, y - x⟫_ℝ ≤ (G y z).ofLp j)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ j : Fin p, (gVec Pξ G xHat).ofLp j ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σc : ℝ} (hσc : 0 < σc)
    (hG_lt : ∀ x ∈ C, ∀ j : Fin p,
      ∫ z, Real.exp (((G x z).ofLp j - (gVec Pξ G x).ofLp j) ^ 2 / σc ^ 2) ∂Pξ ≤ Real.exp 1)
    {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ1 : 1 < ρ)
    (hσc_bd : σc * ρ ≤ κg * R * Real.sqrt (K : ℝ)) (hp : 0 < p) :
    let M1 := kappa0 κf ε0 R + kappa1 ε0 R + kappa2 p νg κg ε0 R / Real.sqrt (K : ℝ) +
      2 * kappa3 p νg κg ε0 R + (16 * beta0 p νg κg R / ε0) * (ρ + Real.log ((K : ℝ) + 1))
    P.real {ω | ∃ k ≤ K,
        M1 ≤ ‖slpmmDual C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) x0 ξ k ω‖} ≤
      Real.exp (-ρ) := by
  classical
  intro M1
  have hM1_eq : M1 = dualM1 p K νg κf κg ε0 R ρ := rfl
  have hPξ_prob : IsProbabilityMeasure Pξ := isProbabilityMeasure_of_map (hξ 0) (hξ_ident 0)
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  obtain ⟨hεν, _⟩ := slater_eps_le_nu_and_beta0 Pξ hG_meas hG_bdd hκg hR hxHat hslater hp
  have hνg : 0 < νg := hε0.trans_le hεν
  set sK := Real.sqrt (K : ℝ)
  set σ := 1 / sK
  set α := sK
  have hsK_pos : 0 < sK := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hα : 0 < α := hsK_pos
  have hασ : α * σ = 1 := by dsimp only [α, σ]; field_simp [hsK_pos.ne']
  set β0 := beta0 p νg κg R
  set θMid := dualThetaMid p K νg κf κg ε0 R ρ
  set A := θMid + σ * β0
  set D2 := dualCrossingD2 p K νg κf κg ε0 R ρ
  let B : ℕ → ℝ := fun τ ↦ dualCrossingB p K τ νg κf κg ε0 R ρ
  obtain ⟨hθMid_pos, hA_lt_M1, hM1_pos⟩ :=
    dual_crossing_constants_pos (p := p) hK hε0 hεν hκf hκg hR (by linarith : 0 ≤ ρ)
  rw [← hM1_eq] at hA_lt_M1 hM1_pos
  have hA_eq : θMid + β0 / sK = A := by dsimp only [A, σ]; ring
  rw [hA_eq] at hA_lt_M1
  let lam := fun l ω ↦ slpmmDual C G v0 v σ α x0 ξ l ω
  let xk := fun l ω ↦ slpmmPrimal C G v0 v σ α x0 ξ l ω
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun l ω ↦
    if θMid < ‖lam l ω‖ ∧ ‖lam l ω‖ < M1 then (2 * σ) • lam l ω else 0
  let D : ℕ → Ω → ℝ := fun l ω ↦ ⟪w l ω, G xHat (ξ l ω) - gVec Pξ G xHat⟫_ℝ
  have hw_meas : ∀ l, Measurable[prefixFiltration ξ hξ l] (w l) := fun l ↦ by
    have hlam_l : Measurable[prefixFiltration ξ hξ l] (lam l) :=
      (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ l).snd
    have hnorm_l := continuous_norm.measurable.comp hlam_l
    exact Measurable.ite ((hnorm_l measurableSet_Ioi).inter (hnorm_l measurableSet_Iio))
      (hlam_l.const_smul (2 * σ)) measurable_const
  have hw_bdd : ∀ l ω, ‖w l ω‖ ≤ 2 * σ * M1 := fun l ω ↦ by
    dsimp only [w]
    split_ifs with hcond
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hcond.2.le (by positivity)
    · rw [norm_zero]; positivity
  let E : ℕ × ℕ → Set Ω := fun q ↦
    if q.1 + 1 < q.2 ∧ q.2 ≤ K then
      {ω | B (q.2 - (q.1 + 1)) ≤ ∑ l ∈ Finset.Ico (q.1 + 1) (q.1 + 1 + (q.2 - (q.1 + 1))), D l ω}
    else ∅
  have hcover : {ω | ∃ k ≤ K, M1 ≤ ‖lam k ω‖} ⊆
      ⋃ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), E q := by
    intro ω hω
    set k' := Nat.find hω
    have hk'_spec : k' ≤ K ∧ M1 ≤ ‖lam k' ω‖ := Nat.find_spec hω
    obtain ⟨hk'_le, hk'_ge⟩ := hk'_spec
    have hk'_min : ∀ l < k', ‖lam l ω‖ < M1 := fun l hl ↦ by
      have hnot := Nat.find_min hω hl
      push Not at hnot
      exact hnot (hl.le.trans hk'_le)
    have hk'_pos : 0 < k' := by
      by_contra! h0
      have hk0 : k' = 0 := by omega
      rw [hk0] at hk'_ge
      simp only [lam, slpmmDual_zero, norm_zero] at hk'_ge
      linarith
    let S : Finset ℕ := (Finset.range k').filter (fun t ↦ ‖lam t ω‖ ≤ θMid)
    have h0_mem : 0 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'_pos, by
        simp only [lam, slpmmDual_zero, norm_zero]; exact hθMid_pos.le⟩
    let t0 := S.max' ⟨0, h0_mem⟩
    obtain ⟨ht0_lt, ht0_le_θ⟩ :=
      Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)
    rw [Finset.mem_range] at ht0_lt
    have ht01_le_A : ‖lam (t0 + 1) ω‖ ≤ A := by
      have hstep := abs_norm_slpmmDual_succ_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd
        hκg hσ hα hx0 ξ t0 ω
      dsimp only [A]; linarith [(abs_le.mp hstep).2]
    have ht01_lt_k' : t0 + 1 < k' := by
      by_contra! hge
      have heq : t0 + 1 = k' := by omega
      rw [heq] at ht01_le_A; linarith
    let τ := k' - (t0 + 1)
    have hτ_eq : t0 + 1 + τ = k' := by omega
    have hstep_D : ∀ l ∈ Finset.Ico (t0 + 1) (t0 + 1 + τ),
        (‖lam (l + 1) ω‖ ^ 2 - ‖lam l ω‖ ^ 2) -
          (‖xHat - xk l ω‖ ^ 2 - ‖xHat - xk (l + 1) ω‖ ^ 2) + D2 ≤ D l ω := fun l hl ↦ by
      rw [Finset.mem_Ico] at hl
      have hl_lt : l < k' := by omega
      have hl_gt : θMid < ‖lam l ω‖ := by
        by_contra! hle
        have := Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt, hle⟩)
        omega
      have hw_eq : w l ω = (2 * σ) • lam l ω :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hl_gt, hk'_min l hl_lt⟩)
      have hDl_eq : D l ω = 2 * σ * ⟪lam l ω, G xHat (ξ l ω)⟫_ℝ -
          2 * σ * ⟪lam l ω, gVec Pξ G xHat⟫_ℝ := by
        dsimp only [D]; rw [hw_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right]; ring
      have hsl_l := inner_gVec_slater_le hε0 hslater (slpmmDual_ofLp_nonneg C G v0 v σ α x0 ξ l ω)
      have hsl_θ : -2 * σ * ⟪lam l ω, gVec Pξ G xHat⟫_ℝ ≥ 2 * σ * ε0 * θMid := by
        have h1 := mul_le_mul_of_nonneg_left hsl_l (by positivity : 0 ≤ 2 * σ)
        have h2 := mul_le_mul_of_nonneg_left hl_gt.le (by positivity : 0 ≤ 2 * σ * ε0)
        linarith
      have hsq := slpmmDual_norm_sq_step_le' hC_ne hC_comp hC_conv hC_diam hG_bdd hv0_bdd hv_sub
        hσ hα hx0 hxHat ξ l ω
      rw [hασ, one_mul] at hsq
      have hD2_eq : D2 = 2 * σ * ε0 * θMid - 2 * σ * κf * R - σ ^ 2 * νg ^ 2 := rfl
      rw [hD2_eq]
      dsimp only [lam, xk] at hsq ⊢
      linarith
    have hsum_D := Finset.sum_le_sum hstep_D
    have htel : ∀ r : ℕ,
        ∑ l ∈ Finset.Ico (t0 + 1) (t0 + 1 + r),
          ((‖lam (l + 1) ω‖ ^ 2 - ‖lam l ω‖ ^ 2) -
            (‖xHat - xk l ω‖ ^ 2 - ‖xHat - xk (l + 1) ω‖ ^ 2) + D2) =
        (‖lam (t0 + 1 + r) ω‖ ^ 2 - ‖lam (t0 + 1) ω‖ ^ 2) -
          (‖xHat - xk (t0 + 1) ω‖ ^ 2 - ‖xHat - xk (t0 + 1 + r) ω‖ ^ 2) + (r : ℝ) * D2 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show t0 + 1 + (r + 1) = (t0 + 1 + r) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), ih]
        push_cast; ring
    rw [htel τ, hτ_eq] at hsum_D
    have hmem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ (t0 + 1) ω
    have hdist_sq : ‖xHat - xk (t0 + 1) ω‖ ^ 2 - ‖xHat - xk k' ω‖ ^ 2 ≤ R ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hC_diam xHat hxHat _ hmem) 2,
        sq_nonneg ‖xHat - xk k' ω‖]
    have hB_le : B τ ≤ ∑ l ∈ Finset.Ico (t0 + 1) (t0 + 1 + τ), D l ω := by
      have hBeq : B τ = M1 ^ 2 - A ^ 2 - R ^ 2 + (τ : ℝ) * D2 := rfl
      rw [hBeq, hτ_eq]
      linarith [pow_le_pow_left₀ hM1_pos.le hk'_ge 2,
        pow_le_pow_left₀ (norm_nonneg _) ht01_le_A 2]
    refine Set.mem_biUnion (x := (t0, k')) ?_ ?_
    · exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
    · dsimp only [E]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨ht01_lt_k', hk'_le⟩)]
      exact hB_le
  have hterm_bd : ∀ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
      P.real (E q) ≤ Real.exp (-ρ) / ((K : ℝ) + 1) ^ 2 := fun q _ ↦ by
    dsimp only [E]
    split_ifs with hq
    · set τ := q.2 - (q.1 + 1)
      have hτ : 1 ≤ τ := by omega
      obtain ⟨_, _, hM1_pos'⟩ :=
        dual_crossing_constants_pos (p := p) hK hε0 hεν hκf hκg hR (by linarith : 0 ≤ ρ)
      obtain ⟨hεH_ge, hH_pos, hB_pos, hB_sq⟩ :=
        dual_crossing_B_sq_ge (p := p) (K := K) (τ := τ) hK hτ hε0 hεν hκf hκg hR
          (by linarith : 0 ≤ ρ)
      have hexp_ge := dual_crossing_max_ge hp hK hτ hε0 hνg hσc hρ1 hM1_pos' hH_pos hσc_bd
        hεH_ge hB_sq
      have hprob := measureReal_sum_Ico_ge_le_exp_neg_max hG_meas hG_bdd hσ hxHat hξ hξ_indep
        hξ_ident hσc hp hνg (hG_lt xHat hxHat) hw_meas hw_bdd hM1_pos hB_pos (q.1 + 1) hτ
      dsimp only at hprob
      rw [hM1_eq] at hprob
      refine hprob.trans ((Real.exp_le_exp.mpr (neg_le_neg hexp_ge)).trans_eq ?_)
      have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      rw [neg_add, Real.exp_add, Real.exp_neg,
        show (2 : ℝ) * Real.log ((K : ℝ) + 1) = Real.log (((K : ℝ) + 1) ^ 2) by
          rw [Real.log_pow]; ring,
        Real.exp_neg, Real.exp_log (pow_pos hK1_pos 2), div_eq_mul_inv]
    · rw [measureReal_empty]; positivity
  calc P.real {ω | ∃ k ≤ K, M1 ≤ ‖lam k ω‖}
      ≤ P.real (⋃ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), E q) :=
        measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), P.real (E q) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          (Real.exp (-ρ) / ((K : ℝ) + 1) ^ 2) := Finset.sum_le_sum hterm_bd
    _ = Real.exp (-ρ) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        have hK1_ne : ((K : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hK1_ne]

end SimultaneousDualBound

/-! ### High-probability constraint violation rate (`th:cons-pr`) -/

section ConstraintRate

variable {n p : ℕ} {Ξ Ω : Type*}

private lemma convexOn_G_of_subgrad {C : Set (EuclideanSpace ℝ (Fin n))} (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (j : Fin p),
      (G x z).ofLp j + ⟪v x z j, y - x⟫_ℝ ≤ (G y z).ofLp j)
    (j : Fin p) (z : Ξ) :
    ConvexOn ℝ C fun x ↦ (G x z).ofLp j := by
  refine ⟨hC_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set w := a • x + b • y
  have hw : w ∈ C := hC_conv hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hv_sub w hw x hx z j) ha
  have h2 := mul_le_mul_of_nonneg_left (hv_sub w hw y hy z j) hb
  have hin : a * ⟪v w z j, x - w⟫_ℝ + b * ⟪v w z j, y - w⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
    have hzero : a • (x - w) + b • (y - w) = 0 := by
      dsimp only [w]
      calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (1 - (a + b)) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    rw [hzero, inner_zero_right]
  dsimp only; simp only [smul_eq_mul]
  have hadd : (a + b) * (G w z).ofLp j +
      (a * ⟪v w z j, x - w⟫_ℝ + b * ⟪v w z j, y - w⟫_ℝ) ≤
      a * (G x z).ofLp j + b * (G y z).ofLp j := by linarith
  rwa [hab, one_mul, hin, add_zero] at hadd

private lemma gVec_ofLp_le_subgrad_slater [MeasurableSpace Ξ] (Pξ : Measure Ξ)
    [IsProbabilityMeasure Pξ] {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    {νg κg ε0 : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z (j : Fin p), ‖v x z j‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (j : Fin p),
      (G x z).ofLp j + ⟪v x z j, y - x⟫_ℝ ≤ (G y z).ofLp j)
    {x xHat : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hxHat : xHat ∈ C)
    (hslater : ∀ j : Fin p, (gVec Pξ G xHat).ofLp j ≤ -ε0) (i : Fin p) :
    (gVec Pξ G x).ofLp i ≤ κg * R - ε0 := by
  have hGx_int := integrable_G_of_bdd Pξ hG_meas hG_bdd hx
  have hGxHat_int := integrable_G_of_bdd Pξ hG_meas hG_bdd hxHat
  have hix_int : Integrable (fun z ↦ (G x z).ofLp i) Pξ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp hGx_int
  have hixHat_int : Integrable (fun z ↦ (G xHat z).ofLp i) Pξ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp hGxHat_int
  have hpt : (fun z ↦ (G x z).ofLp i) ≤ fun z ↦ (G xHat z).ofLp i + κg * R := fun z ↦ by
    have hcs := (abs_real_inner_le_norm (v x z i) (xHat - x)).trans
      (mul_le_mul (hv_bdd x hx z i) (hC_diam xHat hxHat x hx) (norm_nonneg _) hκg)
    linarith [hv_sub x hx xHat hxHat z i, (abs_le.mp hcs).1]
  have hint := integral_mono hix_int (hixHat_int.add (integrable_const _)) hpt
  change ∫ z, (G x z).ofLp i ∂Pξ ≤ ∫ z, ((G xHat z).ofLp i + κg * R) ∂Pξ at hint
  rw [integral_add hixHat_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← gVec_ofLp_apply hGx_int i, ← gVec_ofLp_apply hGxHat_int i] at hint
  linarith [hslater i]

private lemma avg_G_ofLp_le_of_slpmm {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (j : Fin p), ‖v x z j‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) {K : ℕ} (hK : 1 ≤ K) (ω : Ω) (i : Fin p) :
    (1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, (G (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω)).ofLp i ≤
      (1 / (σ * (K : ℝ))) * ‖slpmmDual C G v0 v σ α x0 ξ K ω‖ +
        (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
        (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) *
          ∑ k ∈ Finset.range K, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let xk := fun k ↦ slpmmPrimal C G v0 v σ α x0 ξ k ω
  let lamk := fun k ↦ slpmmDual C G v0 v σ α x0 ξ k ω
  have hstep : ∀ k ∈ Finset.range K,
      (G (xk k) (ξ k ω)).ofLp i ≤
        (1 / σ) * ((lamk (k + 1)).ofLp i - (lamk k).ofLp i) +
          (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
          (Real.sqrt (p : ℝ) * κg ^ 2 / α) * ‖lamk k‖ := fun k _ ↦ by
    have hxk_mem : xk k ∈ C := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
    have ha2 := gVec_ofLp_le_of_slpmmStep hC_ne hC_comp hC_conv hσ hα hxk_mem (lamk k)
      (v0 (xk k) (ξ k ω)) (G (xk k) (ξ k ω)) (v (xk k) (ξ k ω))
      (hv0_bdd _ hxk_mem _) (hG_bdd _ hxk_mem _) (hv_bdd _ hxk_mem _) hκg i
    have hlam_succ : slpmmDualStep σ (lamk k) (G (xk k) (ξ k ω)) (v (xk k) (ξ k ω))
        (xk k) (slpmmStep C σ α (xk k) (lamk k) (v0 (xk k) (ξ k ω))
          (G (xk k) (ξ k ω)) (v (xk k) (ξ k ω))) = lamk (k + 1) :=
      (slpmmDual_succ C G v0 v σ α x0 ξ k ω).symm
    dsimp only at ha2; rw [hlam_succ] at ha2
    linarith [show (κg / α) * (κf + Real.sqrt (p : ℝ) * κg * ‖lamk k‖ +
          Real.sqrt (p : ℝ) * νg * κg * σ) =
        (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
          (Real.sqrt (p : ℝ) * κg ^ 2 / α) * ‖lamk k‖ by ring]
  have htel : ∑ k ∈ Finset.range K, ((lamk (k + 1)).ofLp i - (lamk k).ofLp i) =
      (lamk K).ofLp i := by
    rw [Finset.sum_range_sub (fun k ↦ (lamk k).ofLp i)]; simp [lamk]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htel,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
  have hlamK_mul := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_ofLp_le_norm (lamk K) i)) (by positivity : 0 ≤ 1 / (σ * (K : ℝ)))
  refine hmul.trans ?_
  rw [show (1 / (K : ℝ)) * ((1 / σ) * (lamk K).ofLp i +
        (K : ℝ) * ((κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ)) +
        (Real.sqrt (p : ℝ) * κg ^ 2 / α) * ∑ k ∈ Finset.range K, ‖lamk k‖) =
      (1 / (σ * (K : ℝ))) * (lamk K).ofLp i +
        (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
        (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) * ∑ k ∈ Finset.range K, ‖lamk k‖ by
    field_simp [hK_pos.ne', hσ.ne', hα.ne']]
  linarith

/-- High-probability `O(log K / √K)` constraint violation bound for the Cesàro-averaged SLPMM
iterate `x̂^K` under step parameters `σ = 1 / √K` and `α = √K`. -/
theorem high_prob_constraint_rate [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ j : Fin p, Measurable (Function.uncurry fun x z ↦ v x z j))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (j : Fin p), ‖v x z j‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (j : Fin p),
      (G x z).ofLp j + ⟪v x z j, y - x⟫_ℝ ≤ (G y z).ofLp j)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ j : Fin p, (gVec Pξ G xHat).ofLp j ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {σc : ℝ} (hσc : 0 < σc)
    (hG_lt : ∀ x ∈ C, ∀ j : Fin p,
      ∫ z, Real.exp (((G x z).ofLp j - (gVec Pξ G x).ofLp j) ^ 2 / σc ^ 2) ∂Pξ ≤ Real.exp 1)
    {K : ℕ} (hK : 1 ≤ K)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin p) :
    P.real {ω |
        (gVec Pξ G
          (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) x0 ξ K ω)).ofLp i ≤
        (theta1 p νg κg ε0 R σc * ρ + theta2 p νg κf κg ε0 R +
            theta3 p νg κg ε0 R * Real.log ((K : ℝ) + 1)) /
          Real.sqrt (K : ℝ) +
        theta4 p νg κg ε0 R / (K : ℝ)} ≥
      1 - Real.exp (-ρ ^ 2 / 3) - Real.exp (-ρ) := by
  have hp : 0 < p := Fin.pos i
  have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := zero_lt_one.trans_le h1_le_K
  set sK := Real.sqrt (K : ℝ)
  set σ := 1 / sK
  set α := sK
  have hsK_pos : 0 < sK := Real.sqrt_pos.mpr hK_pos
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hα : 0 < α := hsK_pos
  set RHS : ℝ := (theta1 p νg κg ε0 R σc * ρ + theta2 p νg κf κg ε0 R +
      theta3 p νg κg ε0 R * Real.log ((K : ℝ) + 1)) / sK +
    theta4 p νg κg ε0 R / (K : ℝ)
  rcases le_or_gt ρ 1 with hρ1 | hρ1
  · exact (one_sub_exp_le_zero_of_le_one hρ hρ1).trans measureReal_nonneg
  have hPξ_prob : IsProbabilityMeasure Pξ := isProbabilityMeasure_of_map (hξ 0) (hξ_ident 0)
  rcases le_or_gt νg RHS with hν_le | hRHS_lt_ν
  · have huniv : {ω | (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ≤ RHS} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have havg_mem := slpmmAvg_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ hK ω
      exact ((le_abs_self _).trans (abs_ofLp_le_norm _ i)).trans
        ((norm_gVec_le Pξ hG_bdd havg_mem).trans hν_le)
    rw [ge_iff_le, huniv, probReal_univ]
    linarith [Real.exp_pos (-ρ ^ 2 / 3), Real.exp_pos (-ρ)]
  rcases le_or_gt (κg * R - ε0) RHS with hsub_le | hRHS_lt_sub
  · have huniv : {ω | (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ≤ RHS} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (gVec_ofLp_le_subgrad_slater Pξ hC_diam hG_meas hG_bdd hv_bdd hκg hv_sub
        (slpmmAvg_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ hK ω) hxHat hslater i).trans hsub_le
    rw [ge_iff_le, huniv, probReal_univ]
    linarith [Real.exp_pos (-ρ ^ 2 / 3), Real.exp_pos (-ρ)]
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  obtain ⟨hεν, _⟩ := slater_eps_le_nu_and_beta0 Pξ hG_meas hG_bdd hκg hR hxHat hslater hp
  have hνg_nn : 0 ≤ νg := (hε0.trans_le hεν).le
  set M1 : ℝ := dualM1 p K νg κf κg ε0 R ρ
  have hsK_sq : sK ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
  have hRHS_eq : RHS =
      (σc * ρ + (1 + Real.sqrt (p : ℝ) * κg ^ 2) * M1 + κg * κf) / sK +
        (Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) := by
    have hd1 : theta4 p νg κg ε0 R / (K : ℝ) = (theta4 p νg κg ε0 R / sK) / sK := by
      rw [← hsK_sq, pow_two sK, div_mul_eq_div_div]
    have hd2 : (Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) =
        ((Real.sqrt (p : ℝ) * νg * κg ^ 2) / sK) / sK := by
      rw [← hsK_sq, pow_two sK, div_mul_eq_div_div]
    dsimp only [RHS, M1, dualM1, sK]
    rw [hd1, hd2, theta1_def, theta2_def, theta3_def, theta4_def]
    field_simp [hsK_pos.ne', hε0.ne']; ring
  obtain ⟨_, _, hM1_pos⟩ :=
    dual_crossing_constants_pos (p := p) hK hε0 hεν hκf hκg hR hρ
  have hσc_bd : σc * ρ ≤ κg * R * sK := by
    have hRHS_ge : σc * ρ / sK ≤ RHS := by
      rw [hRHS_eq]
      have h1 : σc * ρ / sK ≤ (σc * ρ + (1 + Real.sqrt (p : ℝ) * κg ^ 2) * M1 + κg * κf) / sK :=
        div_le_div_of_nonneg_right
          (by linarith [show 0 ≤ (1 + Real.sqrt (p : ℝ) * κg ^ 2) * M1 + κg * κf by positivity])
          hsK_pos.le
      linarith [show 0 ≤ (Real.sqrt (p : ℝ) * νg * κg ^ 2) / (K : ℝ) by positivity]
    exact ((div_lt_iff₀ hsK_pos).mp (hRHS_ge.trans_lt (hRHS_lt_sub.trans (by linarith)))).le
  have hG_int : ∀ x ∈ C, Integrable (G x) Pξ :=
    fun x hx ↦ integrable_G_of_bdd Pξ hG_meas hG_bdd hx
  have hG_exp : ∀ x ∈ C,
      Integrable (fun z ↦ Real.exp (((G x z).ofLp i - (gVec Pξ G x).ofLp i) ^ 2 / σc ^ 2)) Pξ :=
    fun x hx ↦ by
      have hm : Measurable
          (fun z ↦ Real.exp (((G x z).ofLp i - (gVec Pξ G x).ofLp i) ^ 2 / σc ^ 2)) :=
        Real.continuous_exp.measurable.comp
          (((((PiLp.continuous_apply 2 _ i).measurable.comp
            (hG_meas.comp (measurable_const.prodMk measurable_id))).sub
            measurable_const).pow_const 2).div_const (σc ^ 2))
      refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
        (Real.exp ((2 * νg) ^ 2 / σc ^ 2)) (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σc))
      have hd : |(G x z).ofLp i - (gVec Pξ G x).ofLp i| ≤ 2 * νg := by
        have h1 := (abs_ofLp_le_norm (G x z) i).trans (hG_bdd x hx z)
        have h2 := (abs_ofLp_le_norm (gVec Pξ G x) i).trans (norm_gVec_le Pξ hG_bdd hx)
        exact (abs_sub _ _).trans (by linarith)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hg_conv : ConvexOn ℝ C fun x ↦ (gVec Pξ G x).ofLp i :=
    convexOn_gVec_ofLp hC_conv (fun j z ↦ convexOn_G_of_subgrad hC_conv hv_sub j z) hG_int i
  let Good : Set Ω := {ω | (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ≤ RHS}
  let Bad1 : Set Ω := {ω | ρ * σc / sK ≤
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (gVec Pξ G (slpmmPrimal C G v0 v σ α x0 ξ k ω)).ofLp i -
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (G (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω)).ofLp i}
  let Bad2 : Set Ω := {ω | ∃ k ≤ K, M1 ≤ ‖slpmmDual C G v0 v σ α x0 ξ k ω‖}
  have hcover_univ : Set.univ ⊆ Good ∪ (Bad1 ∪ Bad2) := by
    intro ω _
    by_cases hb1 : ω ∈ Bad1
    · exact Or.inr (Or.inl hb1)
    · by_cases hb2 : ω ∈ Bad2
      · exact Or.inr (Or.inr hb2)
      · refine Or.inl ?_
        change ¬(ρ * σc / sK ≤ _) at hb1
        have hnb1 := not_le.mp hb1
        have hnb2 : ∀ k ≤ K, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ < M1 := fun k hk ↦ by
          by_contra! hge; exact hb2 ⟨k, hk, hge⟩
        have hjensen : (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ≤
            (1 / (K : ℝ)) *
              ∑ k ∈ Finset.range K, (gVec Pξ G (slpmmPrimal C G v0 v σ α x0 ξ k ω)).ofLp i := by
          rw [slpmmAvg_def, Finset.smul_sum, one_div, Finset.mul_sum]
          simpa [smul_eq_mul] using hg_conv.map_sum_le
            (t := Finset.range K) (w := fun _ ↦ (K : ℝ)⁻¹)
            (p := fun k ↦ slpmmPrimal C G v0 v σ α x0 ξ k ω)
            (fun _ _ ↦ by positivity) (by simp [hK_pos.ne'])
            (fun k _ ↦ slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω)
        have hdet := avg_G_ofLp_le_of_slpmm hC_ne hC_comp hC_conv hG_bdd hv0_bdd hv_bdd hκg
          hσ hα hx0 ξ hK ω i
        have hsum_lam_le : ∑ k ∈ Finset.range K, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ≤
            (K : ℝ) * M1 :=
          (Finset.sum_le_sum fun k hk ↦
            (hnb2 k (Nat.le_of_lt (Finset.mem_range.mp hk))).le).trans_eq (by simp)
        have hdet_M1 : (1 / (σ * (K : ℝ))) * ‖slpmmDual C G v0 v σ α x0 ξ K ω‖ +
            (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
            (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) *
              ∑ k ∈ Finset.range K, ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ≤
            (1 / (σ * (K : ℝ))) * M1 + (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
              (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) * ((K : ℝ) * M1) := by
          linarith [mul_le_mul_of_nonneg_left (hnb2 K le_rfl).le
              (by positivity : 0 ≤ 1 / (σ * (K : ℝ))),
            mul_le_mul_of_nonneg_left hsum_lam_le
              (by positivity : 0 ≤ Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ)))]
        have halg : ρ * σc / sK + ((1 / (σ * (K : ℝ))) * M1 +
            (κg / α) * (κf + Real.sqrt (p : ℝ) * νg * κg * σ) +
            (Real.sqrt (p : ℝ) * κg ^ 2 / (α * (K : ℝ))) * ((K : ℝ) * M1)) = RHS := by
          rw [hRHS_eq]
          dsimp only [α, σ]
          rw [← hsK_sq, pow_two sK]
          field_simp [hsK_pos.ne']; ring
        change (gVec Pξ G (slpmmAvg C G v0 v σ α x0 ξ K ω)).ofLp i ≤ RHS
        linarith
  have hprob1 : P.real Bad1 ≤ Real.exp (-ρ ^ 2 / 3) :=
    measureReal_avg_gVec_sub_G_ge_le_exp hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
      hσ hα hx0 hξ hξ_indep hξ_ident hσc i hG_int hG_exp (fun x hx ↦ hG_lt x hx i) hK hρ
  have hprob2 : P.real Bad2 ≤ Real.exp (-ρ) :=
    measureReal_exists_le_norm_slpmmDual_ge_le hC_ne hC_comp hC_conv hC_diam hG_meas hv0_meas
      hv_meas hG_bdd hv0_bdd hv_bdd hκg hv_sub hx0 hxHat hε0 hslater hξ hξ_indep hξ_ident
      hσc hG_lt hK hρ1 hσc_bd hp
  have hunion : 1 ≤ P.real Good + P.real Bad1 + P.real Bad2 := by
    calc (1 : ℝ)
        = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real (Good ∪ (Bad1 ∪ Bad2)) := measureReal_mono hcover_univ (measure_ne_top P _)
      _ ≤ P.real Good + P.real (Bad1 ∪ Bad2) := measureReal_union_le _ _
      _ ≤ P.real Good + (P.real Bad1 + P.real Bad2) := by
          linarith [measureReal_union_le (μ := P) Bad1 Bad2]
      _ = P.real Good + P.real Bad1 + P.real Bad2 := by ring
  rw [ge_iff_le]
  linarith

end ConstraintRate

end Papers.arxiv_2106_11577
