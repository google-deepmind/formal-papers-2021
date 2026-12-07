module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03820.Defs
public import Papers.arxiv_2111_03820.AppendixLemmas
public import Papers.arxiv_2111_03820.NetworkConsensus
public import Papers.arxiv_2111_03820.ForwardDeviation
public import Papers.arxiv_2111_03820.ExampleWitness
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Convex.Jensen

/-!
# Convergence Analysis and Main Theorem for DPG-RR (`arXiv:2111.03820v2`)

Formalizes Section IV-C and `Theorem \ref{con_theo}` of Xia Jiang, Xianlin Zeng, Jian Sun, Jie
Chen, and Lihua Xie, *Distributed stochastic proximal algorithm with random reshuffling for
non-smooth finite-sum optimization* (`arXiv:2111.03820v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2111_03820.summable_sum_norm_outerIterates_sub_epochMean`,
  `Papers.arxiv_2111_03820.con_theo_consensus`,
  `Papers.arxiv_2111_03820.con_theo_consensus_stepSize`:
  **Theorem `con_theo` Part (1)** — summability and `lim_{t → ∞} ‖x_{j,t} - x̄_t‖ = 0` for
  every agent `j`, every positive step size `γ > 0`, and every permutation sequence `ω`.
* `Papers.arxiv_2111_03820.con_theo_pointwise_rate`,
  `Papers.arxiv_2111_03820.con_theo_rate`,
  `Papers.arxiv_2111_03820.con_theo_rate_of_eq_FStar`,
  `Papers.arxiv_2111_03820.con_theo`:
  **Theorem `con_theo` Part (2)** and unified main theorem — unconditional `O(1/T + 1/√T)`
  pointwise and expected convergence rate under literal Assumptions 1 and 2 for all `m, n ≥ 1`.
* `Papers.arxiv_2111_03820.one_step_bregman_pointwise`,
  `Papers.arxiv_2111_03820.bregman_diff_expectation_ge`,
  `Papers.arxiv_2111_03820.one_step_expected_lyapunov`,
  `Papers.arxiv_2111_03820.con_theo_bregman_explicit_bound`,
  `Papers.arxiv_2111_03820.con_theo_rate_via_bregman`:
  Section IV-C Bregman variance-reduced proof route (`\eqref{inxsubstar}` through
  `\eqref{fsubexpec}`) under component convexity of `f̄_i` and `2 ≤ n`.
* `Papers.arxiv_2111_03820.example1_convergence`:
  end-to-end joint instantiation of all main theorems on the concrete heterogeneous `3`-agent
  logistic regression + `ℓ₁` problem over the time-varying network `Matrix.lazyPeriodicFinThree`.

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* `Theorem \ref{con_theo}` Part (1) (L639–644, L775–776):
  `summable_sum_norm_outerIterates_sub_epochMean`, `con_theo_consensus`,
  `con_theo_consensus_stepSize`.
* `Theorem \ref{con_theo}` Part (2) (L639–645, L777–922): `con_theo_pointwise_rate`,
  `con_theo_rate`, `con_theo_rate_of_eq_FStar`, `con_theo`, `one_step_bregman_pointwise`,
  `bregman_diff_expectation_ge`, `one_step_expected_lyapunov`, `con_theo_bregman_explicit_bound`,
  `con_theo_rate_via_bregman`.
* `Example 1` & Section V `\eqref{black_box}` convergence instantiation (L537–538, L926–930):
  `example1_convergence`.

## Formalization Notes

* `con_theo_rate` and `con_theo` hold unconditionally under literal `Assumption1` and
  `Assumption2` for all `m, n ≥ 1` and `1 ≤ T`, while `con_theo_rate_via_bregman` formalizes the
  Section IV-C Bregman route for `2 ≤ T` (`M ≤ √6 / (6 L n) ⇒ γ ≤ √3 / (6 L n)`); see
  `README.md#formalization-notes` Item 3.
-/

public section

namespace Papers.arxiv_2111_03820

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Gradient

variable {m n d : ℕ}

private lemma sum_fin_const_real (c : ℝ) : ∑ _j : Fin m, c = (m : ℝ) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma integrable_finset_sum_real {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (ℕ → Equiv.Perm (Fin n)) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (dpgRRMeasure n)) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (dpgRRMeasure n) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_real {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (ℕ → Equiv.Perm (Fin n)) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (dpgRRMeasure n)) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂dpgRRMeasure n = ∑ i ∈ s, ∫ ω, f i ω ∂dpgRRMeasure n := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih =>
    have hs := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s)) (integrable_finset_sum_real s hs), ih hs]

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (K : ℕ) :
    ∑ s ∈ Finset.range K, f (s + 1) = ∑ t ∈ Finset.Icc 1 K, f t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    ring

private lemma summable_poly_geom_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c₀ c₁ c₂ : ℝ) :
    Summable fun k : ℕ ↦ (c₀ + c₁ * (k : ℝ) + c₂ * (k : ℝ) ^ 2) * r ^ k := by
  have s0 := (summable_natPow_mul_geometric 0 hr0 hr1).mul_left c₀
  have s1 := (summable_natPow_mul_geometric 1 hr0 hr1).mul_left c₁
  have s2 := (summable_natPow_mul_geometric 2 hr0 hr1).mul_left c₂
  exact ((s0.add s1).add s2).congr fun k ↦ by simp only [pow_zero, pow_one]; ring

private lemma sqrt_add_four_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : Real.sqrt (a + b + c + d) ≤
      Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  have h2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y :=
    fun x y hx hy ↦ Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]⟩
  have s1 := h2 (a + b + c) d (by positivity) hd
  have s2 := h2 (a + b) c (by positivity) hc
  have s3 := h2 a b ha hb
  linarith

private lemma sq_integral_le_integral_sq_dpgRR (n : ℕ) {f : (ℕ → Equiv.Perm (Fin n)) → ℝ}
    (hf : Integrable f (dpgRRMeasure n))
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) (dpgRRMeasure n)) :
    (∫ ω, f ω ∂dpgRRMeasure n) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂dpgRRMeasure n := by
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  set c : ℝ := ∫ ω, f ω ∂dpgRRMeasure n
  have hnn : 0 ≤ ∫ ω, (f ω ^ 2 - (2 * c) * f ω + c ^ 2) ∂dpgRRMeasure n :=
    integral_nonneg fun ω ↦ show 0 ≤ f ω ^ 2 - (2 * c) * f ω + c ^ 2 by
      nlinarith [sq_nonneg (f ω - c)]
  have hsub : ∫ ω, (f ω ^ 2 - (2 * c) * f ω) ∂dpgRRMeasure n =
      (∫ ω, f ω ^ 2 ∂dpgRRMeasure n) - (2 * c) * c := by
    have h1 := integral_sub hf2 (hf.const_mul (2 * c))
    have h2 : ∫ ω, (2 * c) * f ω ∂dpgRRMeasure n = (2 * c) * c := integral_const_mul (2 * c) f
    linarith
  have hadd : ∫ ω, (f ω ^ 2 - (2 * c) * f ω + c ^ 2) ∂dpgRRMeasure n =
      (∫ ω, (f ω ^ 2 - (2 * c) * f ω) ∂dpgRRMeasure n) +
        ∫ _ : ℕ → Equiv.Perm (Fin n), c ^ 2 ∂dpgRRMeasure n :=
    integral_add (hf2.sub (hf.const_mul (2 * c))) (integrable_const (c ^ 2))
  simp only [integral_const, probReal_univ, one_smul] at hadd
  linarith

private lemma objective_avgOutput_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) {T : ℕ} (hT : 1 ≤ T) :
    P.objective (avgOutput P N γ x₀ ω T) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, P.objective (epochMean P N γ x₀ ω t) := by
  have hF_conv : ConvexOn ℝ Set.univ P.objective := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [FiniteSumProblem.objective_def, smul_eq_mul]
    have hf := hA.f_convex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hφ := hA.φ_convex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hf hφ
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by simp [Nat.card_Icc]
  have hw0 : ∀ t ∈ Finset.Icc 1 T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hT_pos.ne']
  have hj := hF_conv.map_sum_le hw0 hw1 fun t _ ↦ Set.mem_univ (epochMean P N γ x₀ ω t)
  simpa only [avgOutput_eq_mean_epochMean, Finset.smul_sum, smul_eq_mul, Finset.mul_sum] using hj

private lemma running_quad_bound {u sqSeq obj dSeq lamSeq : ℕ → ℝ} {u₀ : ℝ}
    (hsq0 : sqSeq 0 = u₀ ^ 2) (hu0 : u 0 = u₀) (hu_nn : ∀ k, 0 ≤ u k)
    (hsq_nn : ∀ k, 0 ≤ sqSeq k) (hu_sq : ∀ k, u k ^ 2 ≤ sqSeq k)
    (hobj_nn : ∀ k, 0 ≤ obj k) (hd_nn : ∀ k, 0 ≤ dSeq k) (hlam_nn : ∀ k, 0 ≤ lamSeq k)
    (hstep : ∀ k, sqSeq (k + 1) + obj k ≤ sqSeq k + dSeq k + 2 * lamSeq k * u (k + 1))
    {T : ℕ} {A B D : ℝ} (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hD_nn : 0 ≤ D)
    (hlam_sum : ∑ s ∈ Finset.range T, lamSeq s ≤ A)
    (hd_sum : ∑ s ∈ Finset.range T, dSeq s ≤ B + D) :
    (∀ s ∈ Finset.range T, u (s + 1) ≤ 2 * A + u₀ + Real.sqrt B + Real.sqrt D) ∧
      ∑ s ∈ Finset.range T, obj s ≤
        u₀ ^ 2 + B + D + 2 * A * (2 * A + u₀ + Real.sqrt B + Real.sqrt D) := by
  let S : ℕ → ℝ := fun r ↦ u₀ ^ 2 + ∑ s ∈ Finset.range r, dSeq s
  let lam : ℕ → ℝ := fun r ↦ if r = 0 then 0 else 2 * lamSeq (r - 1)
  have hS_mono : Monotone S := fun a b hab ↦ by
    dsimp only [S]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun s _ _ ↦ hd_nn s]
  have hlam_pos : ∀ r, 0 ≤ lam r := fun r ↦ by
    dsimp only [lam]; split_ifs; · exact le_rfl
    · exact mul_nonneg (by norm_num) (hlam_nn (r - 1))
  have htel : ∀ K : ℕ, sqSeq K + ∑ s ∈ Finset.range K, obj s ≤
      S K + ∑ r ∈ Finset.Icc 1 K, lam r * u r := fun K ↦ by
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.range K) ↦ hstep s
    simp only [Finset.sum_add_distrib] at hsum
    have hsub : (∑ s ∈ Finset.range K, sqSeq (s + 1)) - ∑ s ∈ Finset.range K, sqSeq s =
        sqSeq K - u₀ ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub sqSeq K, hsq0]
    have hlam_eq : (∑ s ∈ Finset.range K, 2 * lamSeq s * u (s + 1)) =
        ∑ r ∈ Finset.Icc 1 K, lam r * u r := by
      rw [← sum_range_succ_eq_sum_Icc (fun r ↦ lam r * u r) K]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [lam]
    dsimp only [S]; linarith
  have hrec : ∀ K : ℕ, 1 ≤ K → u K ^ 2 ≤ S K + ∑ r ∈ Finset.Icc 1 K, lam r * u r := fun K _ ↦ by
    have hobj : 0 ≤ ∑ s ∈ Finset.range K, obj s := Finset.sum_nonneg fun s _ ↦ hobj_nn s
    linarith [hu_sq K, htel K]
  have hlam_half : ∀ R : ℕ, (1 / 2) * ∑ r ∈ Finset.Icc 1 R, lam r =
      ∑ s ∈ Finset.range R, lamSeq s := fun R ↦ by
    rw [← sum_range_succ_eq_sum_Icc lam R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [lam, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have hus_all : ∀ s ∈ Finset.range T, u (s + 1) ≤ 2 * A + u₀ + Real.sqrt B + Real.sqrt D := by
    intro s hs
    have hs1T : s + 1 ≤ T := Finset.mem_range.mp hs
    have hus := usseq hu_nn hS_mono (by simp [hu0, S]) hlam_pos hrec (s + 1)
    have hlam_le : (1 / 2) * ∑ r ∈ Finset.Icc 1 (s + 1), lam r ≤ A := by
      rw [hlam_half (s + 1)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs1T)
        fun q _ _ ↦ hlam_nn q).trans hlam_sum
    have hS_le : S (s + 1) ≤ u₀ ^ 2 + B + D := by
      have h1 := hS_mono hs1T
      dsimp only [S] at h1; linarith
    have hb_nn : 0 ≤ (1 / 2) * ∑ r ∈ Finset.Icc 1 (s + 1), lam r := by
      rw [hlam_half (s + 1)]; exact Finset.sum_nonneg fun q _ ↦ hlam_nn q
    have hsq1 : S (s + 1) + ((1 / 2) * ∑ r ∈ Finset.Icc 1 (s + 1), lam r) ^ 2 ≤
        u₀ ^ 2 + B + D + A ^ 2 := by nlinarith
    have hsq2 := (Real.sqrt_le_sqrt hsq1).trans
      (sqrt_add_four_le (sq_nonneg u₀) hB_nn hD_nn (sq_nonneg A))
    rw [Real.sqrt_sq (hu0 ▸ hu_nn 0), Real.sqrt_sq hA_nn] at hsq2
    linarith
  refine ⟨hus_all, ?_⟩
  have hsum_lam : ∑ r ∈ Finset.Icc 1 T, lam r * u r ≤
      2 * A * (2 * A + u₀ + Real.sqrt B + Real.sqrt D) := by
    rw [← sum_range_succ_eq_sum_Icc (fun r ↦ lam r * u r) T]
    have h1 : (∑ s ∈ Finset.range T, lam (s + 1) * u (s + 1)) ≤
        (∑ s ∈ Finset.range T, lam (s + 1)) * (2 * A + u₀ + Real.sqrt B + Real.sqrt D) :=
      (Finset.sum_le_sum fun s hs ↦
        mul_le_mul_of_nonneg_left (hus_all s hs) (hlam_pos (s + 1))).trans_eq
        (Finset.sum_mul _ _ _).symm
    have h2 : ∑ s ∈ Finset.range T, lam (s + 1) ≤ 2 * A := by
      have h3 := hlam_half T
      rw [← sum_range_succ_eq_sum_Icc lam T] at h3
      linarith
    have hfac_nn : 0 ≤ 2 * A + u₀ + Real.sqrt B + Real.sqrt D := by
      have := hu0 ▸ hu_nn 0; have := Real.sqrt_nonneg B; have := Real.sqrt_nonneg D; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hfac_nn)
  have hST : S T ≤ u₀ ^ 2 + B + D := by dsimp only [S]; linarith
  linarith [htel T, hsq_nn T]

/-! ### 1. Consensus convergence (`Theorem \ref{con_theo}` Part 1) -/

section ConsensusConvergence

/-- Summability of the total consensus deviation `∑_j ‖x_{j,t} - x̄_t‖` across epochs `t : ℕ`
for every positive step size `γ > 0` and every sample permutation sequence `ω`. -/
theorem summable_sum_norm_outerIterates_sub_epochMean {P : FiniteSumProblem m n d}
    (hA : Assumption1 P) {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) :
    Summable (fun t : ℕ ↦
      ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖) := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by have := hA.hm; omega
    have hzero : (fun t : ℕ ↦
        ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖) = 0 := by
      ext t; simp [outerIterates_sub_epochMean_eq_zero_of_eq_one hm_eq P N γ x₀ ω t]
    rw [hzero]; exact summable_zero
  · have hm : 2 ≤ m := by omega
    let maj : ℕ → ℝ := fun t ↦ if t = 0 then
      ∑ j : Fin m, ‖outerIterates P N γ x₀ ω 0 j - epochMean P N γ x₀ ω 0‖
      else 2 * (m : ℝ) * netGamma m N * netXi m N ^ t *
        (Cq P γ x₀ + Cq1 P γ * ((t - 1 : ℕ) : ℝ) + Cq2 P γ * ((t - 1 : ℕ) : ℝ) ^ 2)
    have hmaj_sum : Summable maj := by
      rw [← summable_nat_add_iff 1]
      have hs := summable_poly_geom_of_lt_one (netXi_nonneg hN) (netXi_lt_one hm hN)
        (2 * (m : ℝ) * netGamma m N * netXi m N * Cq P γ x₀)
        (2 * (m : ℝ) * netGamma m N * netXi m N * Cq1 P γ)
        (2 * (m : ℝ) * netGamma m N * netXi m N * Cq2 P γ)
      exact hs.congr fun t ↦ by
        dsimp only [maj]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          pow_succ']
        ring
    refine Summable.of_nonneg_of_le
      (fun t ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj_sum
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [maj]
    · dsimp only [maj]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt ht)]
      have hfac : 0 ≤ 2 * (m : ℝ) * netGamma m N * netXi m N ^ t := by
        have := netGamma_nonneg hN; have := pow_nonneg (netXi_nonneg hN) t; positivity
      exact (ite_seq_c hm hA hN hγ x₀ ω ht).trans
        (mul_le_mul_of_nonneg_left (qbound_lemma hA hN hγ le_rfl x₀ ω (t - 1)) hfac)

/-- Asymptotic consensus of DPG-RR: under `Assumption1 P` and `Assumption2 N`, for every positive
step size `γ > 0`, initial point `x₀`, and sample permutation sequence `ω`, the agent iterates
`x_{j,t}` satisfy `lim_{t → ∞} ‖x_{j,t} - x̄_t‖ = 0` for every agent `j : Fin m`. -/
theorem con_theo_consensus {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) :
    Summable (fun t : ℕ ↦
        ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖) ∧
      Tendsto (fun t : ℕ ↦
        ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖)
        atTop (𝓝 0) ∧
      (∀ j : Fin m,
        Tendsto (fun t : ℕ ↦ ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖)
          atTop (𝓝 0)) ∧
      (∀ j : Fin m,
        Tendsto (fun t : ℕ ↦ outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t)
          atTop (𝓝 0)) := by
  have hsum := summable_sum_norm_outerIterates_sub_epochMean hA hN hγ x₀ ω
  have htend_sum := hsum.tendsto_atTop_zero
  have htend_j : ∀ j : Fin m,
      Tendsto (fun t : ℕ ↦ ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖)
        atTop (𝓝 0) := fun j ↦
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ Finset.single_le_sum
        (f := fun j ↦ ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) htend_sum
  exact ⟨hsum, htend_sum, htend_j, fun j ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (htend_j j)⟩

/-- Asymptotic consensus of DPG-RR specialized to the step-size schedule `γ = M / √T` with `0 < M`
and `1 ≤ T`. -/
theorem con_theo_consensus_stepSize {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {M : ℝ} (hM0 : 0 < M)
    {T : ℕ} (hT : 1 ≤ T) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) :
    let γ := M / Real.sqrt T
    Summable (fun t : ℕ ↦
        ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖) ∧
      Tendsto (fun t : ℕ ↦
        ∑ j : Fin m, ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖)
        atTop (𝓝 0) ∧
      (∀ j : Fin m,
        Tendsto (fun t : ℕ ↦ ‖outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t‖)
          atTop (𝓝 0)) ∧
      (∀ j : Fin m,
        Tendsto (fun t : ℕ ↦ outerIterates P N γ x₀ ω t j - epochMean P N γ x₀ ω t)
          atTop (𝓝 0)) :=
  con_theo_consensus hA hN (div_pos hM0 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))) x₀ ω

end ConsensusConvergence

/-! ### 2. Unconditional `O(1/T + 1/√T)` rate (`Theorem \ref{con_theo}` Part 2) -/

section UnconditionalConvergenceRate

/-- Global `(n * L)`-smoothness quadratic upper bound for `P.globalSmooth` under `Assumption1 P`.
-/
theorem globalSmooth_apply_le_add_inner_add_sq {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (x y : EuclideanSpace ℝ (Fin d)) :
    P.globalSmooth y ≤ P.globalSmooth x + ⟪gradient P.globalSmooth x, y - x⟫ +
      ((n : ℝ) * P.L / 2) * ‖y - x‖ ^ 2 := by
  rw [P.globalSmooth_eq_sum_sampleAvgFun, P.globalSmooth_eq_sum_sampleAvgFun,
    hA.gradient_globalSmooth_eq, sum_inner]
  calc ∑ i : Fin n, P.sampleAvgFun i y
      ≤ ∑ i : Fin n, (P.sampleAvgFun i x + ⟪gradient (P.sampleAvgFun i) x, y - x⟫ +
          P.L / 2 * ‖y - x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦
            (hA.hasLipschitzGrad_sampleAvgFun i).apply_le_add_inner_add_div_norm_sq x y
    _ = (∑ i : Fin n, P.sampleAvgFun i x) +
          (∑ i : Fin n, ⟪gradient (P.sampleAvgFun i) x, y - x⟫) +
          ((n : ℝ) * P.L / 2) * ‖y - x‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Combined convexity and `(n * L)`-smoothness gradient inequality for `P.globalSmooth`:
`f(y) - f(z) ≤ ⟪y - z, ∇ f(x)⟫ + (n * L / 2) * ‖y - x‖^2`. -/
theorem globalSmooth_sub_le_inner_add_sq {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    P.globalSmooth y - P.globalSmooth z ≤
      ⟪y - z, gradient P.globalSmooth x⟫ + ((n : ℝ) * P.L / 2) * ‖y - x‖ ^ 2 := by
  have hconv : P.globalSmooth x + ⟪gradient P.globalSmooth x, z - x⟫ ≤ P.globalSmooth z := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
    have hg : HasFDerivAt P.globalSmooth
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient P.globalSmooth x))
        (x + (0 : ℝ) • (z - x)) := by
      rw [zero_smul, add_zero, hA.gradient_globalSmooth_eq]
      exact hA.hasGradientAt_globalSmooth x
    have hd : HasDerivAt (fun t : ℝ ↦ P.globalSmooth (x + t • (z - x)))
        ⟪gradient P.globalSmooth x, z - x⟫ 0 := by
      have hd0 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg hline
      rwa [InnerProductSpace.toDual_apply_apply] at hd0
    have hsec : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (P.globalSmooth (x + t • (z - x)) - P.globalSmooth x) / t ≤
          P.globalSmooth z - P.globalSmooth x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have h1 : x + t • (z - x) = (1 - t) • x + t • z := by module
      have h2 := hA.f_convex.2 (Set.mem_univ x) (Set.mem_univ z)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [h1]
      simp only [smul_eq_mul] at h2
      rw [div_le_iff₀ ht.1]
      nlinarith
    have hlim : Tendsto (fun t : ℝ ↦ (P.globalSmooth (x + t • (z - x)) - P.globalSmooth x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪gradient P.globalSmooth x, z - x⟫) := by
      simpa [smul_eq_mul, inv_mul_eq_div] using
        hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    linarith [le_of_tendsto hlim hsec]
  have hsm := globalSmooth_apply_le_add_inner_add_sq hA x y
  have hinner : ⟪gradient P.globalSmooth x, x - z⟫ + ⟪gradient P.globalSmooth x, y - x⟫ =
      ⟪y - z, gradient P.globalSmooth x⟫ := by
    rw [← inner_add_right, show (x - z) + (y - x) = y - z by abel, real_inner_comm]
  have hneg : -⟪gradient P.globalSmooth x, z - x⟫ = ⟪gradient P.globalSmooth x, x - z⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith

private lemma norm_epochInnerMean_sub_epochMean_le {P : FiniteSumProblem m n d}
    (hA : Assumption1 P) (N : TimeVaryingNetwork m) {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) (i : Fin n) :
    ‖epochInnerMean P N γ x₀ ω t i.val - epochMean P N γ x₀ ω t‖ ≤ γ * (n : ℝ) * P.Gf := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hA.hm
  rw [epochInnerMean_def, epochMean_def, agentMean_def, agentMean_def, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  have hsum : ‖∑ j : Fin m,
        (epochInner P N γ x₀ ω t i.val j - outerIterates P N γ x₀ ω t j)‖ ≤
      (m : ℝ) * (γ * (n : ℝ) * P.Gf) :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦
        norm_epochInner_sub_outerIterates_le hA N hγ x₀ ω t i.isLt.le j).trans_eq
        (sum_fin_const_real _)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])

/-- Pointwise one-step Lyapunov bound under literal `Assumption1` and `Assumption2` whenever
`0 < γ ≤ γMax` and `γ * n * L ≤ 1`. -/
theorem one_step_unconditional_pointwise {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (hγL : γ * (n : ℝ) * P.L ≤ 1)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ^ 2 +
        2 * γ * (P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar) ≤
      ‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 +
        2 * γ * seqBeps P N γ γMax x₀ t +
        2 * (γ * (n : ℝ) * seqBe P N γMax x₀ t +
              γ ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) +
              Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t) *
            ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ := by
  obtain ⟨p, dBar, hstep, hp_norm, -, hd_eps⟩ := aver_up_subgrad_witness hA hN hγ x₀ ω t
  obtain ⟨he_le, heps_le, hsq_le⟩ := e_sum_pro hA hN hγ hγMax x₀ ω t
  set xt := epochMean P N γ x₀ ω t
  set xNext := epochMean P N γ x₀ ω (t + 1)
  set gBar := ∑ i : Fin n, gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)
  set eSum := ∑ i : Fin n, gradError P N γ x₀ ω t i
  set delta := gBar - gradient P.globalSmooth xt
  have hdelta_eq : delta = ∑ i : Fin n,
      (gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) -
        gradient (P.sampleAvgFun (ω t i)) xt) := by
    dsimp only [delta, gBar]
    rw [hA.gradient_globalSmooth_eq xt,
      ← Fintype.sum_equiv (ω t) (fun i ↦ gradient (P.sampleAvgFun (ω t i)) xt)
        (fun i ↦ gradient (P.sampleAvgFun i) xt) (fun _ ↦ rfl),
      Finset.sum_sub_distrib]
  have hdelta_norm : ‖delta‖ ≤ γ * P.L * (n : ℝ) ^ 2 * P.Gf := by
    rw [hdelta_eq]
    refine (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ P.L * (γ * (n : ℝ) * P.Gf)) fun i _ ↦ ?_).trans_eq ?_
    · exact ((hA.hasLipschitzGrad_sampleAvgFun (ω t i)).lipschitz _ _).trans
        (mul_le_mul_of_nonneg_left
          (norm_epochInnerMean_sub_epochMean_le hA N hγ.le x₀ ω t i) hA.L_pos.le)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have heSum_norm : ‖eSum‖ ≤ (n : ℝ) * (seqBe P N γMax x₀ t + γ * (2 * P.L * (n : ℝ) * P.Gf)) :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ he_le i).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hp_bound : ‖p‖ ≤ Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t := by
    have hnn := proxError_nonneg hA N hγ x₀ ω t
    calc ‖p‖ ≤ Real.sqrt (2 * γ * proxError P N γ x₀ ω t) := hp_norm
      _ = Real.sqrt (2 * γ) * Real.sqrt (proxError P N γ x₀ ω t) := Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t :=
          mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)
  have herr_tot : ‖γ • (delta + eSum) + p‖ ≤
      γ * (n : ℝ) * seqBe P N γMax x₀ t +
        γ ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) +
        Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t := by
    have hγde : ‖γ • (delta + eSum)‖ ≤ γ * ‖delta + eSum‖ := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have htri := (norm_add_le (γ • (delta + eSum)) p).trans
      (add_le_add (hγde.trans (mul_le_mul_of_nonneg_left (norm_add_le delta eSum) hγ.le)) le_rfl)
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hdelta_norm heSum_norm) hγ.le
    linarith
  have hdecomp : xt - xNext =
      γ • gradient P.globalSmooth xt + γ • dBar + (γ • (delta + eSum) + p) := by
    have h1 : xt - xNext = γ • gBar + γ • eSum + p + γ • dBar := hstep
    have h2 : gBar = gradient P.globalSmooth xt + delta := by dsimp only [delta]; abel
    rw [h1, h2, smul_add, smul_add]; abel
  have hsq : ‖xt - P.xStar‖ ^ 2 =
      ‖xt - xNext‖ ^ 2 +
        2 * γ * ⟪xNext - P.xStar, gradient P.globalSmooth xt⟫ +
        2 * γ * ⟪xNext - P.xStar, dBar⟫ +
        2 * ⟪xNext - P.xStar, γ • (delta + eSum) + p⟫ +
        ‖xNext - P.xStar‖ ^ 2 := by
    rw [show xt - P.xStar = (xt - xNext) + (xNext - P.xStar) by abel, norm_add_sq_real, hdecomp,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (gradient P.globalSmooth xt), real_inner_comm dBar,
      real_inner_comm (γ • (delta + eSum) + p)]
    ring
  have hf_bound : 2 * γ * (P.globalSmooth xNext - P.globalSmooth P.xStar) ≤
      2 * γ * ⟪xNext - P.xStar, gradient P.globalSmooth xt⟫ + ‖xt - xNext‖ ^ 2 := by
    have hf1 := globalSmooth_sub_le_inner_add_sq hA xt xNext P.xStar
    have hf2 := mul_le_mul_of_nonneg_left hf1 (by positivity : 0 ≤ 2 * γ)
    have hquad : 2 * γ * (((n : ℝ) * P.L / 2) * ‖xNext - xt‖ ^ 2) ≤ ‖xt - xNext‖ ^ 2 := by
      rw [norm_sub_rev xNext xt, show 2 * γ * (((n : ℝ) * P.L / 2) * ‖xt - xNext‖ ^ 2) =
        (γ * (n : ℝ) * P.L) * ‖xt - xNext‖ ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_right hγL (sq_nonneg ‖xt - xNext‖)
      linarith
    linarith
  have hφ_bound : 2 * γ * (P.φ xNext - P.φ P.xStar) ≤
      2 * γ * ⟪xNext - P.xStar, dBar⟫ + 2 * γ * seqBeps P N γ γMax x₀ t := by
    have hd1 := mem_epsSubdiff_real_iff.mp hd_eps P.xStar
    rw [show P.xStar - xNext = -(xNext - P.xStar) by abel, inner_neg_right,
      real_inner_comm (xNext - P.xStar) dBar] at hd1
    have hd2 : P.φ xNext - P.φ P.xStar ≤ ⟪xNext - P.xStar, dBar⟫ + seqBeps P N γ γMax x₀ t := by
      linarith
    linarith [mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 2 * γ)]
  have hcs : -2 * ⟪xNext - P.xStar, γ • (delta + eSum) + p⟫ ≤
      2 * (γ * (n : ℝ) * seqBe P N γMax x₀ t +
            γ ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) +
            Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t) *
          ‖xNext - P.xStar‖ := by
    have h1 := neg_le_abs ⟪xNext - P.xStar, γ • (delta + eSum) + p⟫
    have h2 := (abs_real_inner_le_norm (xNext - P.xStar) (γ • (delta + eSum) + p)).trans
      (mul_le_mul_of_nonneg_left herr_tot (norm_nonneg _))
    linarith
  have hobj : P.objective xNext - P.objective P.xStar =
      (P.globalSmooth xNext - P.globalSmooth P.xStar) + (P.φ xNext - P.φ P.xStar) := by
    simp only [FiniteSumProblem.objective_def]; ring
  rw [hobj]; linarith

/-- Uniform-in-`T` drift/error series constant `A` for the unconditional rate bound. -/
noncomputable def conTheoUncondConstA (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  M * (n : ℝ) * (∑' r : ℕ, seqBe P N M x₀ r) +
    M ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) +
    ∑' r : ℕ, seqSqrtGammaBsqrtEpsBound P N M x₀ r

/-- Definitional formula for `conTheoUncondConstA`. -/
theorem conTheoUncondConstA_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    conTheoUncondConstA P N M x₀ =
      M * (n : ℝ) * (∑' r : ℕ, seqBe P N M x₀ r) +
        M ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) +
        ∑' r : ℕ, seqSqrtGammaBsqrtEpsBound P N M x₀ r := by rfl

/-- Uniform-in-`T` proximal-error series constant `B` for the unconditional rate bound. -/
noncomputable def conTheoUncondConstB (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ∑' r : ℕ, seqGammaBepsBound P N M x₀ r

/-- Definitional formula for `conTheoUncondConstB`. -/
theorem conTheoUncondConstB_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    conTheoUncondConstB P N M x₀ = 2 * ∑' r : ℕ, seqGammaBepsBound P N M x₀ r := by rfl

/-- Explicit `T`-independent `1 / √T` rate constant under literal Assumptions 1 and 2. -/
noncomputable def conTheoUncondRateConst (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let A := conTheoUncondConstA P N M x₀
  let B := conTheoUncondConstB P N M x₀
  (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
    2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B)) / (2 * M)

/-- Definitional formula for `conTheoUncondRateConst`. -/
theorem conTheoUncondRateConst_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    conTheoUncondRateConst P N M x₀ =
      let A := conTheoUncondConstA P N M x₀
      let B := conTheoUncondConstB P N M x₀
      (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
        2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B)) / (2 * M) := by rfl

/-- Pointwise-in-`ω` `O(1 / √T)` optimality-gap bound under literal `Assumption1 P` and
`Assumption2 N` for `γ = M / √T`, `0 < M ≤ √6 / (6 L n)`, and every `T ≥ 1`. -/
theorem con_theo_pointwise_rate {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {M : ℝ} (hM0 : 0 < M)
    (hM : M ≤ Real.sqrt 6 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n))
    {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar ∧
      P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar ≤
        conTheoUncondRateConst P N M x₀ / Real.sqrt T := by
  refine ⟨sub_nonneg.mpr (hA.isMin_xStar (Set.mem_univ _)), ?_⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_ge1 : 1 ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  set γ : ℝ := M / Real.sqrt T
  have hγ : 0 < γ := div_pos hM0 hsqrtT_pos
  have hγMax : γ ≤ M := div_le_self hM0.le hsqrtT_ge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hA.hn
  have hL_pos : 0 < P.L := hA.L_pos
  have hγL : γ * (n : ℝ) * P.L ≤ 1 := by
    have h1 : γ * ((n : ℝ) * P.L) ≤ (Real.sqrt 6 / (6 * P.L * (n : ℝ))) * ((n : ℝ) * P.L) :=
      mul_le_mul_of_nonneg_right (hγMax.trans hM) (by positivity)
    have h2 : (Real.sqrt 6 / (6 * P.L * (n : ℝ))) * ((n : ℝ) * P.L) = Real.sqrt 6 / 6 := by
      calc (Real.sqrt 6 / (6 * P.L * (n : ℝ))) * ((n : ℝ) * P.L)
          = (Real.sqrt 6 / 6) * ((P.L * (n : ℝ)) / (P.L * (n : ℝ))) := by ring
        _ = (Real.sqrt 6 / 6) * 1 := by rw [div_self (mul_ne_zero hL_pos.ne' hn_pos.ne')]
        _ = Real.sqrt 6 / 6 := mul_one _
    have h3 : Real.sqrt 6 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [mul_assoc]
    linarith
  have hT_γ_sq : (T : ℝ) * γ ^ 2 = M ^ 2 := by
    dsimp only [γ]; rw [div_pow, Real.sq_sqrt hT_pos.le]; field_simp [hT_pos.ne']
  set A := conTheoUncondConstA P N M x₀
  set B := conTheoUncondConstB P N M x₀
  let lamSeq : ℕ → ℝ := fun r ↦ γ * (n : ℝ) * seqBe P N M x₀ r +
    γ ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) +
    Real.sqrt (2 * γ) * seqBsqrtEps P N γ M x₀ r
  let dSeq : ℕ → ℝ := fun r ↦ 2 * γ * seqBeps P N γ M x₀ r
  have hlam_nn : ∀ r, 0 ≤ lamSeq r := fun r ↦ by
    dsimp only [lamSeq]
    have := seqBe_nonneg hA hN hM0.le x₀ r; have := seqBsqrtEps_nonneg hA hN γ hM0.le x₀ r
    have := hA.Gf_pos.le; positivity
  have hd_nn : ∀ r, 0 ≤ dSeq r := fun r ↦
    mul_nonneg (by positivity) (seqBeps_nonneg hA hN hγ.le hM0.le x₀ r)
  have hlam_sum : ∑ r ∈ Finset.range T, lamSeq r ≤ A := by
    dsimp only [lamSeq, A]
    rw [conTheoUncondConstA_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : ∑ r ∈ Finset.range T, γ * (n : ℝ) * seqBe P N M x₀ r ≤
        M * (n : ℝ) * ∑' r : ℕ, seqBe P N M x₀ r := by
      simp_rw [mul_assoc γ (n : ℝ), ← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hγMax hn_pos.le)
        (sum_seqBe_le hA hN hM0.le x₀ T)
        (Finset.sum_nonneg fun r _ ↦ seqBe_nonneg hA hN hM0.le x₀ r) (by positivity)
    have h2 : (T : ℝ) * (γ ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf)) =
        M ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * P.Gf) := by rw [← mul_assoc, hT_γ_sq]
    linarith [sum_sqrt_mul_seqBsqrtEps_le hA hN hγ hγMax x₀ T]
  have hd_sum : ∑ r ∈ Finset.range T, dSeq r ≤ B + 0 := by
    dsimp only [dSeq, B]; rw [conTheoUncondConstB_def]
    simp_rw [mul_assoc (2 : ℝ) γ]
    rw [← Finset.mul_sum]
    linarith [sum_mul_seqBeps_le hA hN hγ hγMax x₀ T]
  have hA_nn : 0 ≤ A := (Finset.sum_nonneg fun r _ ↦ hlam_nn r).trans hlam_sum
  have hB_nn : 0 ≤ B := by linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range T) ↦ hd_nn r]
  have hrun := (running_quad_bound (u₀ := ‖agentMean x₀ - P.xStar‖)
    (u := fun r ↦ ‖epochMean P N γ x₀ ω r - P.xStar‖)
    (sqSeq := fun r ↦ ‖epochMean P N γ x₀ ω r - P.xStar‖ ^ 2)
    (obj := fun r ↦ 2 * γ * (P.objective (epochMean P N γ x₀ ω (r + 1)) - P.objective P.xStar))
    (by simp [epochMean_def]) (by simp [epochMean_def]) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    (fun _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (hA.isMin_xStar (Set.mem_univ _))))
    hd_nn hlam_nn (one_step_unconditional_pointwise hA hN hγ hγMax hγL x₀ ω)
    hA_nn hB_nn le_rfl hlam_sum hd_sum).2
  rw [Real.sqrt_zero, add_zero, add_zero] at hrun
  have h2γT_pos : 0 < 2 * γ * (T : ℝ) := by positivity
  have havg_obj : P.objective (avgOutput P N γ x₀ ω T) - P.objective P.xStar ≤
      (2 * γ * (T : ℝ))⁻¹ *
        (2 * γ * ∑ s ∈ Finset.range T,
          (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar)) := by
    have hj := objective_avgOutput_le hA N γ x₀ ω hT
    rw [← sum_range_succ_eq_sum_Icc (fun r ↦ P.objective (epochMean P N γ x₀ ω r)) T] at hj
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcancel : (2 * γ * (T : ℝ))⁻¹ *
        (2 * γ * ((∑ s ∈ Finset.range T, P.objective (epochMean P N γ x₀ ω (s + 1))) -
          (T : ℝ) * P.objective P.xStar)) =
        (T : ℝ)⁻¹ * (∑ s ∈ Finset.range T, P.objective (epochMean P N γ x₀ ω (s + 1))) -
          P.objective P.xStar := by field_simp [hγ.ne', hT_pos.ne']
    linarith
  have hrate_eq : (2 * γ * (T : ℝ))⁻¹ *
      (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
        2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B)) =
      conTheoUncondRateConst P N M x₀ / Real.sqrt T := by
    rw [conTheoUncondRateConst_def]; dsimp only [A, B, γ]
    have hdivT : (T : ℝ) / Real.sqrt T = Real.sqrt T := by
      rw [div_eq_iff hsqrtT_pos.ne', Real.mul_self_sqrt hT_pos.le]
    have hmul : 2 * (M / Real.sqrt T) * (T : ℝ) = (2 * M) * Real.sqrt T := by
      calc 2 * (M / Real.sqrt T) * (T : ℝ)
          = (2 * M) * ((T : ℝ) / Real.sqrt T) := by ring
        _ = (2 * M) * Real.sqrt T := by rw [hdivT]
    rw [hmul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (2 * M)⁻¹ (Real.sqrt T)⁻¹]
    ring
  rw [← Finset.mul_sum] at hrun
  calc P.objective (avgOutput P N γ x₀ ω T) - P.objective P.xStar
      ≤ (2 * γ * (T : ℝ))⁻¹ *
          (2 * γ * ∑ s ∈ Finset.range T,
            (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar)) := havg_obj
    _ ≤ (2 * γ * (T : ℝ))⁻¹ *
          (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
            2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B)) :=
        mul_le_mul_of_nonneg_left hrun (inv_nonneg.mpr h2γT_pos.le)
    _ = conTheoUncondRateConst P N M x₀ / Real.sqrt T := hrate_eq

/-- Expected `O(1/T + 1/√T)` convergence rate of DPG-RR: under `Assumption1 P` and `Assumption2 N`
with `γ = M / √T`, `0 < M ≤ √6 / (6 L n)`, the expected optimality gap `𝔼[F(x̂_T) - F(x_*)]`
satisfies both an explicit `C / √T` bound for every `T ≥ 1` and
`𝔼[F(x̂_T) - F(x_*)] = O(1/T + 1/√T)` as `T → ∞`. -/
theorem con_theo_rate {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {M : ℝ} (hM0 : 0 < M)
    (hM : M ≤ Real.sqrt 6 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∀ T : ℕ, 1 ≤ T →
      0 ≤ ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        ∂dpgRRMeasure n ∧
      ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        ∂dpgRRMeasure n ≤ conTheoUncondRateConst P N M x₀ / Real.sqrt T) ∧
    (fun T : ℕ ↦
        ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
          ∂dpgRRMeasure n)
      =O[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) + 1 / Real.sqrt T) := by
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  have hbound : ∀ T : ℕ, 1 ≤ T →
      0 ≤ ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        ∂dpgRRMeasure n ∧
      ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        ∂dpgRRMeasure n ≤ conTheoUncondRateConst P N M x₀ / Real.sqrt T := by
    intro T hT
    have hint : Integrable
        (fun ω ↦ P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        (dpgRRMeasure n) :=
      (integrable_objective_avgOutput P N (M / Real.sqrt T) x₀ T).sub (integrable_const _)
    refine ⟨integral_nonneg fun ω ↦ (con_theo_pointwise_rate hA hN hM0 hM x₀ ω hT).1, ?_⟩
    calc ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
          ∂dpgRRMeasure n
        ≤ ∫ _ω, (conTheoUncondRateConst P N M x₀ / Real.sqrt T) ∂dpgRRMeasure n :=
          integral_mono hint (integrable_const _) fun ω ↦
            (con_theo_pointwise_rate hA hN hM0 hM x₀ ω hT).2
      _ = conTheoUncondRateConst P N M x₀ / Real.sqrt T := by
          rw [integral_const, probReal_univ, one_smul]
  refine ⟨hbound, ?_⟩
  rw [isBigO_iff]
  refine ⟨|conTheoUncondRateConst P N M x₀|, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩
  obtain ⟨h0, hle⟩ := hbound T hT
  have hC_nn : 0 ≤ conTheoUncondRateConst P N M x₀ := by
    by_cases hC : 0 ≤ conTheoUncondRateConst P N M x₀
    · exact hC
    · push Not at hC
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
      linarith [div_neg_of_neg_of_pos hC (Real.sqrt_pos.mpr hT_pos)]
  rw [Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (T : ℝ) + 1 / Real.sqrt T),
    abs_of_nonneg hC_nn]
  calc ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        ∂dpgRRMeasure n
      ≤ conTheoUncondRateConst P N M x₀ * (1 / Real.sqrt T) := by
        simpa [div_eq_mul_inv] using hle
    _ ≤ conTheoUncondRateConst P N M x₀ * (1 / (T : ℝ) + 1 / Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ 1 / (T : ℝ) by positivity]) hC_nn

/-- Specialization of `con_theo_rate` expressed directly in terms of `P.FStar` when
`P.FStar = P.objective P.xStar` (`F_* = F(x_*)`). -/
theorem con_theo_rate_of_eq_FStar {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {M : ℝ} (hM0 : 0 < M)
    (hM : M ≤ Real.sqrt 6 / (6 * P.L * (n : ℝ)))
    (hFStar : P.FStar = P.objective P.xStar)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∀ T : ℕ, 1 ≤ T →
      0 ≤ ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.FStar)
        ∂dpgRRMeasure n ∧
      ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.FStar)
        ∂dpgRRMeasure n ≤ conTheoUncondRateConst P N M x₀ / Real.sqrt T) ∧
    (fun T : ℕ ↦
        ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.FStar) ∂dpgRRMeasure n)
      =O[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) + 1 / Real.sqrt T) := by
  simpa only [hFStar] using con_theo_rate hA hN hM0 hM x₀

/-- Main convergence theorem for DPG-RR: under `Assumption1 P` and `Assumption2 N` and step size
`γ = M / √T` with `0 < M ≤ √6 / (6 L n)`, for every `T ≥ 1`:
1. Every agent's local iterate sequence achieves consensus `lim_{t → ∞} ‖x_{j,t} - x̄_t‖ = 0`
   for every sample sequence `ω`.
2. The expected optimality gap of the averaged output `x̂_T` converges at rate `O(1/T + 1/√T)`.
-/
theorem con_theo {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {M : ℝ} (hM0 : 0 < M)
    (hM : M ≤ Real.sqrt 6 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∀ (T : ℕ), 1 ≤ T → ∀ (ω : ℕ → Equiv.Perm (Fin n)) (j : Fin m),
      Tendsto (fun t : ℕ ↦
          ‖outerIterates P N (M / Real.sqrt T) x₀ ω t j -
            epochMean P N (M / Real.sqrt T) x₀ ω t‖)
        atTop (𝓝 0)) ∧
    ((fun T : ℕ ↦
        ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
          ∂dpgRRMeasure n)
      =O[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) + 1 / Real.sqrt T)) :=
  ⟨fun _T hT ω j ↦ (con_theo_consensus_stepSize hA hN hM0 hT x₀ ω).2.2.1 j,
   (con_theo_rate hA hN hM0 hM x₀).2⟩

end UnconditionalConvergenceRate

/-! ### 3. Section IV-C Bregman variance-reduced proof route -/

section BregmanVarianceReducedProof

/-- Pointwise one-step Bregman Lyapunov recursion for `0 < γ ≤ γMax`. -/
theorem one_step_bregman_pointwise {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ γMax : ℝ} (hγ : 0 < γ)
    (hγMax : γ ≤ γMax) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ^ 2 +
        2 * γ * (P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar) ≤
      ‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 -
        2 * γ * ∑ i : Fin n,
          (bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
             (epochInnerMean P N γ x₀ ω t i.val) -
           bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
             (epochInnerMean P N γ x₀ ω t i.val)) +
        2 * γ * seqBeps P N γ γMax x₀ t +
        2 * (γ * (n : ℝ) * seqBe P N γMax x₀ t +
              γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
              Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t) *
            ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ := by
  obtain ⟨p, dBar, hstep, hp_norm, -, hd_eps⟩ := aver_up_subgrad_witness hA hN hγ x₀ ω t
  obtain ⟨he_le, heps_le, hsq_le⟩ := e_sum_pro hA hN hγ hγMax x₀ ω t
  set xt := epochMean P N γ x₀ ω t
  set xNext := epochMean P N γ x₀ ω (t + 1)
  set gBar := ∑ i : Fin n, gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)
  set eSum := ∑ i : Fin n, gradError P N γ x₀ ω t i
  have heSum_norm : ‖eSum‖ ≤ (n : ℝ) * (seqBe P N γMax x₀ t + γ * (2 * P.L * (n : ℝ) * P.Gf)) :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ he_le i).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hp_bound : ‖p‖ ≤ Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t := by
    have hnn := proxError_nonneg hA N hγ x₀ ω t
    calc ‖p‖ ≤ Real.sqrt (2 * γ * proxError P N γ x₀ ω t) := hp_norm
      _ = Real.sqrt (2 * γ) * Real.sqrt (proxError P N γ x₀ ω t) := Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t :=
          mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)
  have herr_tot : ‖γ • eSum + p‖ ≤
      γ * (n : ℝ) * seqBe P N γMax x₀ t +
        γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
        Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t := by
    have hγe : ‖γ • eSum‖ ≤
        γ * ((n : ℝ) * (seqBe P N γMax x₀ t + γ * (2 * P.L * (n : ℝ) * P.Gf))) := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_left heSum_norm hγ.le
    have htri := (norm_add_le (γ • eSum) p).trans (add_le_add hγe hp_bound)
    linarith
  have hsq : ‖xt - P.xStar‖ ^ 2 ≥
      ‖xNext - P.xStar‖ ^ 2 +
        2 * γ * ∑ i : Fin n, ⟪xNext - P.xStar,
          gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)⟫ +
        2 * γ * ⟪xNext - P.xStar, dBar⟫ +
        2 * ⟪xNext - P.xStar, γ • eSum + p⟫ := by
    have h1 : xt - P.xStar = (γ • gBar + γ • dBar + (γ • eSum + p)) + (xNext - P.xStar) := by
      rw [show xt - P.xStar = (xt - xNext) + (xNext - P.xStar) by abel, hstep]; abel
    have hgb : ⟪gBar, xNext - P.xStar⟫ = ∑ i : Fin n, ⟪xNext - P.xStar,
        gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)⟫ := by
      rw [real_inner_comm]; dsimp only [gBar]; exact inner_sum _ _ _
    rw [h1, norm_add_sq_real, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hgb, real_inner_comm (xNext - P.xStar) dBar,
      real_inner_comm (xNext - P.xStar) (γ • eSum + p)]
    linarith [sq_nonneg ‖γ • gBar + γ • dBar + (γ • eSum + p)‖]
  have hbreg_sum : ∑ i : Fin n, ⟪xNext - P.xStar,
        gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)⟫ =
      (P.globalSmooth xNext - P.globalSmooth P.xStar) +
        ∑ i : Fin n,
          (bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
             (epochInnerMean P N γ x₀ ω t i.val) -
           bregmanDivergence (P.sampleAvgFun (ω t i)) xNext
             (epochInnerMean P N γ x₀ ω t i.val)) := by
    simp_rw [inner_sub_xStar_grad_eq_bregman hA, add_sub_assoc]
    rw [Finset.sum_add_distrib, sum_sampleAvgFun_sub_xStar P (ω t) xNext]
  have hφ_bound : 2 * γ * (P.φ xNext - P.φ P.xStar) ≤
      2 * γ * ⟪xNext - P.xStar, dBar⟫ + 2 * γ * seqBeps P N γ γMax x₀ t := by
    have hd1 := mem_epsSubdiff_real_iff.mp hd_eps P.xStar
    rw [show P.xStar - xNext = -(xNext - P.xStar) by abel, inner_neg_right,
      real_inner_comm (xNext - P.xStar) dBar] at hd1
    have hd2 : P.φ xNext - P.φ P.xStar ≤ ⟪xNext - P.xStar, dBar⟫ + seqBeps P N γ γMax x₀ t := by
      linarith
    linarith [mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 2 * γ)]
  have hcs : -2 * ⟪xNext - P.xStar, γ • eSum + p⟫ ≤
      2 * (γ * (n : ℝ) * seqBe P N γMax x₀ t +
            γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
            Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t) *
          ‖xNext - P.xStar‖ := by
    have h1 := neg_le_abs ⟪xNext - P.xStar, γ • eSum + p⟫
    have h2 := (abs_real_inner_le_norm (xNext - P.xStar) (γ • eSum + p)).trans
      (mul_le_mul_of_nonneg_left herr_tot (norm_nonneg _))
    linarith
  have hobj : P.objective xNext - P.objective P.xStar =
      (P.globalSmooth xNext - P.globalSmooth P.xStar) + (P.φ xNext - P.φ P.xStar) := by
    simp only [FiniteSumProblem.objective_def]; ring
  rw [hbreg_sum, mul_add (2 * γ)] at hsq
  rw [hobj]; linarith

/-- Expected Bregman divergence lower bound: under component convexity of `f̄_r`, `2 ≤ n`, and
`0 < γ ≤ √3 / (6 L n)`, the variance-reduced `1 - 12 γ^2 L^2 n^2 ≥ 0` cancellation yields the
explicit lower bound on the expected Bregman difference. -/
theorem bregman_diff_expectation_ge {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (hγ3 : γ ≤ Real.sqrt 3 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∑ i : Fin n, ∫ ω,
        (bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
           (epochInnerMean P N γ x₀ ω t i.val) -
         bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
           (epochInnerMean P N γ x₀ ω t i.val)) ∂dpgRRMeasure n ≥
      -((3 / 2) * γ ^ 2 * P.L * (n : ℝ) ^ 2 * optGradVar P +
        (15 / 2) * γ ^ 2 * P.L * (n : ℝ) * P.Gφ ^ 2 +
        6 * P.L * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
          γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
        2 * P.L * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hA.hn
  have hL_pos : 0 < P.L := hA.L_pos
  have h12_le : 12 * γ ^ 2 * P.L ^ 2 * (n : ℝ) ^ 2 ≤ 1 := by
    have hmul : 6 * P.L * (n : ℝ) * γ ≤ Real.sqrt 3 := by
      have h1 := mul_le_mul_of_nonneg_left hγ3 (by positivity : 0 ≤ 6 * P.L * (n : ℝ))
      rwa [mul_div_cancel₀ _ (by positivity)] at h1
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith [show (6 * P.L * (n : ℝ) * γ) ^ 2 = 3 * (12 * γ ^ 2 * P.L ^ 2 * (n : ℝ) ^ 2) by ring]
  have hfwd : ∑ i : Fin n, ∫ ω,
        bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
          (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n ≤
      (P.L / 2) * ∫ ω, forwardDeviation P N γ x₀ ω t ∂dpgRRMeasure n := by
    have hint_i := fun i : Fin n ↦ integrable_bregman_epochMean_epochInnerMean P N γ x₀ t i
    rw [← integral_finset_sum_real Finset.univ fun i _ ↦ hint_i i, ← integral_const_mul]
    refine integral_mono (integrable_finset_sum_real Finset.univ fun i _ ↦ hint_i i)
      ((integrable_forwardDeviation P N γ x₀ t).const_mul (P.L / 2)) fun ω ↦ ?_
    rw [forwardDeviation_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_sub_rev]
    exact bregmanDivergence_sampleAvgFun_le hA (ω t i) _ _
  have hv := mul_le_mul_of_nonneg_left
    (in_V_lem_repaired_fermat hA hN hconv hn2 hγ hγMax x₀ t)
    (by positivity : 0 ≤ P.L / 2)
  set Bstar : ℝ := ∑ i : Fin n, ∫ ω,
    bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
      (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n
  have hBstar_nn : 0 ≤ Bstar := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun ω ↦ bregmanDivergence_sampleAvgFun_nonneg hA (hconv (ω t i)) _ _
  have hdrop : 0 ≤ (1 - 12 * γ ^ 2 * P.L ^ 2 * (n : ℝ) ^ 2) * Bstar :=
    mul_nonneg (by linarith) hBstar_nn
  have hsplit : ∑ i : Fin n, ∫ ω,
        (bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
           (epochInnerMean P N γ x₀ ω t i.val) -
         bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
           (epochInnerMean P N γ x₀ ω t i.val)) ∂dpgRRMeasure n =
      Bstar - ∑ i : Fin n, ∫ ω,
        bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
          (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_sub (integrable_bregman_epochInnerMean P N γ x₀ P.xStar t i)
        (integrable_bregman_epochMean_epochInnerMean P N γ x₀ t i)
  have halg : (P.L / 2) * (24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * Bstar +
      3 * γ ^ 2 * (n : ℝ) ^ 2 * optGradVar P + 15 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
        γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
      4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t) =
      12 * γ ^ 2 * P.L ^ 2 * (n : ℝ) ^ 2 * Bstar +
        (3 / 2) * γ ^ 2 * P.L * (n : ℝ) ^ 2 * optGradVar P +
        (15 / 2) * γ ^ 2 * P.L * (n : ℝ) * P.Gφ ^ 2 +
        6 * P.L * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
          γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
        2 * P.L * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t := by ring
  rw [ge_iff_le, hsplit]; linarith

/-- Expected one-step Lyapunov descent bound combining `one_step_bregman_pointwise` with
`bregman_diff_expectation_ge`. -/
theorem one_step_expected_lyapunov {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (hγ3 : γ ≤ Real.sqrt 3 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ^ 2 ∂dpgRRMeasure n +
        2 * γ * ∫ ω, (P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar)
          ∂dpgRRMeasure n ≤
      ∫ ω, ‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 ∂dpgRRMeasure n +
        (3 * γ ^ 3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
          15 * γ ^ 3 * P.L * (n : ℝ) * P.Gφ ^ 2 +
          12 * (n : ℝ) ^ 3 * (γ ^ 3 * P.L * seqBe P N γMax x₀ t ^ 2 +
            γ ^ 5 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2)) +
        2 * γ * (1 + 2 * γ * (n : ℝ) * P.L) * seqBeps P N γ γMax x₀ t +
        2 * (γ * (n : ℝ) * seqBe P N γMax x₀ t +
              γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
              Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t) *
            ∫ ω, ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ∂dpgRRMeasure n := by
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  set lam_t : ℝ := γ * (n : ℝ) * seqBe P N γMax x₀ t +
    γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
    Real.sqrt (2 * γ) * seqBsqrtEps P N γ γMax x₀ t
  set breg_t : (ℕ → Equiv.Perm (Fin n)) → ℝ := fun ω ↦ ∑ i : Fin n,
    (bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
       (epochInnerMean P N γ x₀ ω t i.val) -
     bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
       (epochInnerMean P N γ x₀ ω t i.val))
  have hint_sq_next := integrable_norm_epochMean_sub_sq P N γ x₀ P.xStar (t + 1)
  have hint_sq_curr := integrable_norm_epochMean_sub_sq P N γ x₀ P.xStar t
  have hint_obj : Integrable
      (fun ω ↦ 2 * γ * (P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar))
      (dpgRRMeasure n) :=
    ((integrable_objective_epochMean P N γ x₀ (t + 1)).sub
      (integrable_const (P.objective P.xStar))).const_mul (2 * γ)
  have hint_breg : Integrable breg_t (dpgRRMeasure n) :=
    integrable_finset_sum_real Finset.univ fun i _ ↦
      (integrable_bregman_epochInnerMean P N γ x₀ P.xStar t i).sub
        (integrable_bregman_epochMean_epochInnerMean P N γ x₀ t i)
  have hint_norm_next := integrable_norm_epochMean_sub P N γ x₀ P.xStar (t + 1)
  have hint_rhs : Integrable (fun ω ↦ ‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 -
        2 * γ * breg_t ω + 2 * γ * seqBeps P N γ γMax x₀ t +
        2 * lam_t * ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖) (dpgRRMeasure n) :=
    (((hint_sq_curr.sub (hint_breg.const_mul (2 * γ))).add
      (integrable_const (2 * γ * seqBeps P N γ γMax x₀ t))).add
      (hint_norm_next.const_mul (2 * lam_t)))
  have hmono := integral_mono (hint_sq_next.add hint_obj) hint_rhs fun ω ↦
    one_step_bregman_pointwise hA hN hγ hγMax x₀ ω t
  have hlhs : ∫ ω, ((fun ω ↦ ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ^ 2) +
      (fun ω ↦ 2 * γ * (P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar))) ω
        ∂dpgRRMeasure n =
      (∫ ω, ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ^ 2 ∂dpgRRMeasure n) +
        2 * γ * ∫ ω, (P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar)
          ∂dpgRRMeasure n := by
    have hadd := integral_add hint_sq_next hint_obj
    have hmul := integral_const_mul (μ := dpgRRMeasure n) (2 * γ)
      (fun ω ↦ P.objective (epochMean P N γ x₀ ω (t + 1)) - P.objective P.xStar)
    dsimp only [Pi.add_apply]
    linarith
  have h1 : ∫ ω, (‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 - 2 * γ * breg_t ω) ∂dpgRRMeasure n =
      (∫ ω, ‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 ∂dpgRRMeasure n) -
        2 * γ * ∫ ω, breg_t ω ∂dpgRRMeasure n := by
    rw [← integral_const_mul]
    exact integral_sub hint_sq_curr (hint_breg.const_mul (2 * γ))
  have h2 : ∫ ω, (‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 - 2 * γ * breg_t ω +
        2 * γ * seqBeps P N γ γMax x₀ t) ∂dpgRRMeasure n =
      (∫ ω, (‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 - 2 * γ * breg_t ω) ∂dpgRRMeasure n) +
        2 * γ * seqBeps P N γ γMax x₀ t := by
    have hadd := integral_add (hint_sq_curr.sub (hint_breg.const_mul (2 * γ)))
      (integrable_const (2 * γ * seqBeps P N γ γMax x₀ t))
    simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at hadd
    exact hadd
  have hrhs : ∫ ω, (‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 -
        2 * γ * breg_t ω + 2 * γ * seqBeps P N γ γMax x₀ t +
        2 * lam_t * ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖) ∂dpgRRMeasure n =
      (∫ ω, ‖epochMean P N γ x₀ ω t - P.xStar‖ ^ 2 ∂dpgRRMeasure n) -
        2 * γ * (∫ ω, breg_t ω ∂dpgRRMeasure n) +
        2 * γ * seqBeps P N γ γMax x₀ t +
        2 * lam_t * (∫ ω, ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ∂dpgRRMeasure n) := by
    have h3 : ∫ ω, 2 * lam_t * ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ∂dpgRRMeasure n =
        2 * lam_t * ∫ ω, ‖epochMean P N γ x₀ ω (t + 1) - P.xStar‖ ∂dpgRRMeasure n :=
      integral_const_mul _ _
    have h4 := integral_add ((hint_sq_curr.sub (hint_breg.const_mul (2 * γ))).add
          (integrable_const (2 * γ * seqBeps P N γ γMax x₀ t)))
          (hint_norm_next.const_mul (2 * lam_t))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h4
    linarith
  have hbreg_ge := bregman_diff_expectation_ge hA hN hconv hn2 hγ hγMax hγ3 x₀ t
  have hbreg_eq : ∫ ω, breg_t ω ∂dpgRRMeasure n = ∑ i : Fin n, ∫ ω,
      (bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
         (epochInnerMean P N γ x₀ ω t i.val) -
       bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean P N γ x₀ ω (t + 1))
         (epochInnerMean P N γ x₀ ω t i.val)) ∂dpgRRMeasure n :=
    integral_finset_sum_real Finset.univ fun i _ ↦
      (integrable_bregman_epochInnerMean P N γ x₀ P.xStar t i).sub
        (integrable_bregman_epochMean_epochInnerMean P N γ x₀ t i)
  rw [hbreg_eq] at hrhs
  have h2γ_breg := mul_le_mul_of_nonneg_left hbreg_ge (by positivity : 0 ≤ 2 * γ)
  have hring : -(2 * γ * -(3 / 2 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * optGradVar P +
        15 / 2 * γ ^ 2 * P.L * (n : ℝ) * P.Gφ ^ 2 +
        6 * P.L * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
          γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
        2 * P.L * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t)) +
      2 * γ * seqBeps P N γ γMax x₀ t =
      (3 * γ ^ 3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
        15 * γ ^ 3 * P.L * (n : ℝ) * P.Gφ ^ 2 +
        12 * (n : ℝ) ^ 3 * (γ ^ 3 * P.L * seqBe P N γMax x₀ t ^ 2 +
          γ ^ 5 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2)) +
      2 * γ * (1 + 2 * γ * (n : ℝ) * P.L) * seqBeps P N γ γMax x₀ t := by ring
  linarith

/-- Uniform-in-`T` drift/error series constant `A` in the Bregman variance-reduced convergence
bound. -/
noncomputable def conTheoBregmanConstA (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  M * (n : ℝ) * (∑' r : ℕ, seqBe P N M x₀ r) +
    M ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
    ∑' r : ℕ, seqSqrtGammaBsqrtEpsBound P N M x₀ r

/-- Definitional formula for `conTheoBregmanConstA`. -/
theorem conTheoBregmanConstA_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    conTheoBregmanConstA P N M x₀ =
      M * (n : ℝ) * (∑' r : ℕ, seqBe P N M x₀ r) +
        M ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
        ∑' r : ℕ, seqSqrtGammaBsqrtEpsBound P N M x₀ r := by rfl

/-- Uniform-in-`T` error-series constant `B` in the Bregman variance-reduced convergence bound. -/
noncomputable def conTheoBregmanConstB (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  12 * M ^ 3 * P.L * (n : ℝ) ^ 3 * (∑' r : ℕ, (seqBe P N M x₀ r) ^ 2) +
    2 * (1 + 2 * M * (n : ℝ) * P.L) * (∑' r : ℕ, seqGammaBepsBound P N M x₀ r)

/-- Definitional formula for `conTheoBregmanConstB`. -/
theorem conTheoBregmanConstB_def (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (M : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    conTheoBregmanConstB P N M x₀ =
      12 * M ^ 3 * P.L * (n : ℝ) ^ 3 * (∑' r : ℕ, (seqBe P N M x₀ r) ^ 2) +
        2 * (1 + 2 * M * (n : ℝ) * P.L) * (∑' r : ℕ, seqGammaBepsBound P N M x₀ r) := by rfl

/-- Variance-reduced `O(1/T)` rate constant
`(M^2 / 2) * (3 L n^2 σ_*^2 + 15 L n G_φ^2 + 12 n^3 M^2 L (2 L n G_f)^2)`. -/
noncomputable def conTheoBregmanConstD (P : FiniteSumProblem m n d) (M : ℝ) : ℝ :=
  (M ^ 2 / 2) * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
    15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
    12 * (n : ℝ) ^ 3 * M ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2)

/-- Definitional formula for `conTheoBregmanConstD`. -/
theorem conTheoBregmanConstD_def (P : FiniteSumProblem m n d) (M : ℝ) :
    conTheoBregmanConstD P M =
      (M ^ 2 / 2) * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
        15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
        12 * (n : ℝ) ^ 3 * M ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) := by rfl

/-- Explicit Bregman variance-reduced convergence bound: for `2 ≤ n`, component-convex `f̄_r`,
`0 < M ≤ √6 / (6 L n)`, and every `T ≥ 2` (for which `γ = M / √T ≤ √3 / (6 L n)` holds
automatically), `𝔼[F(x̂_T) - F(x_*)]` splits explicitly into the `O(1 / T)` variance/regularization
term `conTheoBregmanConstD P M / T` and the `O(1 / √T)` initialization/consensus/error terms. -/
theorem con_theo_bregman_explicit_bound {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {M : ℝ} (hM0 : 0 < M)
    (hM : M ≤ Real.sqrt 6 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT2 : 2 ≤ T) :
    let A := conTheoBregmanConstA P N M x₀
    let B := conTheoBregmanConstB P N M x₀
    let D0 := conTheoBregmanConstD P M
    ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
        ∂dpgRRMeasure n ≤
      D0 / (T : ℝ) +
        (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
          2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0))) /
          (2 * M * Real.sqrt T) := by
  intro A B D0
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_ge1 : 1 ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ T))
  set γ : ℝ := M / Real.sqrt T
  have hγ : 0 < γ := div_pos hM0 hsqrtT_pos
  have hγMax : γ ≤ M := div_le_self hM0.le hsqrtT_ge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hA.hn
  have hL_pos : 0 < P.L := hA.L_pos
  have hγ3 : γ ≤ Real.sqrt 3 / (6 * P.L * (n : ℝ)) := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : γ ≤ M / Real.sqrt 2 :=
      div_le_div_of_nonneg_left hM0.le hsqrt2_pos (Real.sqrt_le_sqrt (by exact_mod_cast hT2))
    have h2 : M / Real.sqrt 2 ≤ (Real.sqrt 6 / (6 * P.L * (n : ℝ))) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hM hsqrt2_pos.le
    have hsqrt6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h3 : (Real.sqrt 6 / (6 * P.L * (n : ℝ))) / Real.sqrt 2 =
        Real.sqrt 3 / (6 * P.L * (n : ℝ)) := by
      rw [hsqrt6]; field_simp [hsqrt2_pos.ne', hL_pos.ne', hn_pos.ne']
    linarith
  have hT_γ_sq : (T : ℝ) * γ ^ 2 = M ^ 2 := by
    dsimp only [γ]; rw [div_pow, Real.sq_sqrt hT_pos.le]; field_simp [hT_pos.ne']
  let lamSeq : ℕ → ℝ := fun r ↦ γ * (n : ℝ) * seqBe P N M x₀ r +
    γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) +
    Real.sqrt (2 * γ) * seqBsqrtEps P N γ M x₀ r
  let dSeq : ℕ → ℝ := fun r ↦
    (3 * γ ^ 3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
      15 * γ ^ 3 * P.L * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 3 * P.L * seqBe P N M x₀ r ^ 2 +
        γ ^ 5 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2)) +
    2 * γ * (1 + 2 * γ * (n : ℝ) * P.L) * seqBeps P N γ M x₀ r
  have hopt_nn := optGradVar_nonneg P
  have hlam_nn : ∀ r, 0 ≤ lamSeq r := fun r ↦ by
    dsimp only [lamSeq]
    have := seqBe_nonneg hA hN hM0.le x₀ r; have := seqBsqrtEps_nonneg hA hN γ hM0.le x₀ r
    have := hA.Gf_pos.le; positivity
  have hd_nn : ∀ r, 0 ≤ dSeq r := fun r ↦ by
    dsimp only [dSeq]; have := seqBeps_nonneg hA hN hγ.le hM0.le x₀ r; positivity
  have hlam_sum : ∑ r ∈ Finset.range T, lamSeq r ≤ A := by
    dsimp only [lamSeq, A]
    rw [conTheoBregmanConstA_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [mul_assoc γ (n : ℝ)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : γ * ((n : ℝ) * ∑ r ∈ Finset.range T, seqBe P N M x₀ r) ≤
        M * (n : ℝ) * ∑' r : ℕ, seqBe P N M x₀ r := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hγMax hn_pos.le)
        (sum_seqBe_le hA hN hM0.le x₀ T)
        (Finset.sum_nonneg fun r _ ↦ seqBe_nonneg hA hN hM0.le x₀ r) (by positivity)
    have h2 : (T : ℝ) * (γ ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf)) =
        M ^ 2 * (2 * P.L * (n : ℝ) ^ 2 * P.Gf) := by rw [← mul_assoc, hT_γ_sq]
    linarith [sum_sqrt_mul_seqBsqrtEps_le hA hN hγ hγMax x₀ T]
  have hD0_nn : 0 ≤ D0 := by dsimp only [D0]; rw [conTheoBregmanConstD_def]; positivity
  have hd_sum : ∑ r ∈ Finset.range T, dSeq r ≤ B + 2 * γ * D0 := by
    dsimp only [dSeq, B]
    rw [conTheoBregmanConstB_def, Finset.sum_add_distrib]
    have h1 : (∑ r ∈ Finset.range T,
        (3 * γ ^ 3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
          15 * γ ^ 3 * P.L * (n : ℝ) * P.Gφ ^ 2 +
          12 * (n : ℝ) ^ 3 * (γ ^ 3 * P.L * seqBe P N M x₀ r ^ 2 +
            γ ^ 5 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2))) ≤
        2 * γ * D0 + 12 * M ^ 3 * P.L * (n : ℝ) ^ 3 * ∑' r : ℕ, (seqBe P N M x₀ r) ^ 2 := by
      have hsplit : ∀ r : ℕ,
          (3 * γ ^ 3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
            15 * γ ^ 3 * P.L * (n : ℝ) * P.Gφ ^ 2 +
            12 * (n : ℝ) ^ 3 * (γ ^ 3 * P.L * seqBe P N M x₀ r ^ 2 +
              γ ^ 5 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2)) =
          γ ^ 3 * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P + 15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
            12 * (n : ℝ) ^ 3 * γ ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
          12 * (n : ℝ) ^ 3 * γ ^ 3 * P.L * seqBe P N M x₀ r ^ 2 := fun r ↦ by ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hvar_le : (T : ℝ) * (γ ^ 3 * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
            15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
            12 * (n : ℝ) ^ 3 * γ ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2)) ≤
          2 * γ * D0 := by
        have hγ2 : γ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hγ.le hγMax 2
        have hinner : 3 * P.L * (n : ℝ) ^ 2 * optGradVar P + 15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
            12 * (n : ℝ) ^ 3 * γ ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2 ≤
            3 * P.L * (n : ℝ) ^ 2 * optGradVar P + 15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
            12 * (n : ℝ) ^ 3 * M ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ 12 * (n : ℝ) ^ 3 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2 by
            positivity]
        calc (T : ℝ) * (γ ^ 3 * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
              15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
              12 * (n : ℝ) ^ 3 * γ ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2))
            = γ * ((T : ℝ) * γ ^ 2) * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
                15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
                12 * (n : ℝ) ^ 3 * γ ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) := by ring
          _ = γ * M ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
                15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
                12 * (n : ℝ) ^ 3 * γ ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) := by
              rw [hT_γ_sq]
          _ ≤ γ * M ^ 2 * (3 * P.L * (n : ℝ) ^ 2 * optGradVar P +
                15 * P.L * (n : ℝ) * P.Gφ ^ 2 +
                12 * (n : ℝ) ^ 3 * M ^ 2 * P.L * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = 2 * γ * D0 := by dsimp only [D0]; rw [conTheoBregmanConstD_def]; ring
      have hγ3_le : γ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hγ.le hγMax 3
      have hbe2 : 12 * (n : ℝ) ^ 3 * γ ^ 3 * P.L * ∑ r ∈ Finset.range T, seqBe P N M x₀ r ^ 2 ≤
          12 * M ^ 3 * P.L * (n : ℝ) ^ 3 * ∑' r : ℕ, (seqBe P N M x₀ r) ^ 2 := by
        have hc : 12 * (n : ℝ) ^ 3 * γ ^ 3 * P.L ≤ 12 * M ^ 3 * P.L * (n : ℝ) ^ 3 := by
          nlinarith [show (0 : ℝ) ≤ 12 * (n : ℝ) ^ 3 * P.L by positivity]
        exact mul_le_mul hc (sum_seqBe_sq_le P hN M x₀ T)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      linarith
    have h2 : ∑ r ∈ Finset.range T,
        2 * γ * (1 + 2 * γ * (n : ℝ) * P.L) * seqBeps P N γ M x₀ r ≤
        2 * (1 + 2 * M * (n : ℝ) * P.L) * ∑' r : ℕ, seqGammaBepsBound P N M x₀ r := by
      have hc : 2 * (1 + 2 * γ * (n : ℝ) * P.L) ≤ 2 * (1 + 2 * M * (n : ℝ) * P.L) := by
        have : 0 ≤ (n : ℝ) * P.L := by positivity
        nlinarith
      calc ∑ r ∈ Finset.range T, 2 * γ * (1 + 2 * γ * (n : ℝ) * P.L) * seqBeps P N γ M x₀ r
          = 2 * (1 + 2 * γ * (n : ℝ) * P.L) *
              ∑ r ∈ Finset.range T, γ * seqBeps P N γ M x₀ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ 2 * (1 + 2 * M * (n : ℝ) * P.L) * ∑' r : ℕ, seqGammaBepsBound P N M x₀ r :=
            mul_le_mul hc (sum_mul_seqBeps_le hA hN hγ hγMax x₀ T)
              (Finset.sum_nonneg fun r _ ↦
                mul_nonneg hγ.le (seqBeps_nonneg hA hN hγ.le hM0.le x₀ r)) (by positivity)
    linarith
  have hA_nn : 0 ≤ A := (Finset.sum_nonneg fun r _ ↦ hlam_nn r).trans hlam_sum
  have hB_nn : 0 ≤ B := by
    have hts1 : 0 ≤ ∑' r : ℕ, seqGammaBepsBound P N M x₀ r :=
      (Finset.sum_nonneg fun r _ ↦
        mul_nonneg hγ.le (seqBeps_nonneg hA hN hγ.le hM0.le x₀ r)).trans
        (sum_mul_seqBeps_le hA hN hγ hγMax x₀ T)
    have hts2 : 0 ≤ ∑' r : ℕ, (seqBe P N M x₀ r) ^ 2 :=
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (sum_seqBe_sq_le P hN M x₀ T)
    dsimp only [B]; rw [conTheoBregmanConstB_def]; positivity
  have hrun := (running_quad_bound
    (u := fun r ↦ ∫ ω, ‖epochMean P N γ x₀ ω r - P.xStar‖ ∂dpgRRMeasure n)
    (sqSeq := fun r ↦ ∫ ω, ‖epochMean P N γ x₀ ω r - P.xStar‖ ^ 2 ∂dpgRRMeasure n)
    (obj := fun r ↦ 2 * γ * ∫ ω,
      (P.objective (epochMean P N γ x₀ ω (r + 1)) - P.objective P.xStar) ∂dpgRRMeasure n)
    (u₀ := ‖agentMean x₀ - P.xStar‖)
    (by simp [epochMean_def, integral_const, probReal_univ])
    (by simp [epochMean_def, integral_const, probReal_univ])
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun r ↦ sq_integral_le_integral_sq_dpgRR n
      (integrable_norm_epochMean_sub P N γ x₀ P.xStar r)
      (integrable_norm_epochMean_sub_sq P N γ x₀ P.xStar r))
    (fun _ ↦ mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ sub_nonneg.mpr (hA.isMin_xStar (Set.mem_univ _))))
    hd_nn hlam_nn
    (fun k ↦ by
      have hlyap := one_step_expected_lyapunov hA hN hconv hn2 hγ hγMax hγ3 x₀ k
      dsimp only [dSeq, lamSeq]
      linarith)
    hA_nn hB_nn (by positivity : 0 ≤ 2 * γ * D0) hlam_sum hd_sum).2
  have hsqrtD : Real.sqrt (2 * γ * D0) ≤ Real.sqrt (2 * M * D0) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [← Finset.mul_sum] at hrun
  have h2γT_pos : 0 < 2 * γ * (T : ℝ) := by positivity
  have havg_int :
      ∫ ω, (P.objective (avgOutput P N γ x₀ ω T) - P.objective P.xStar) ∂dpgRRMeasure n ≤
      (2 * γ * (T : ℝ))⁻¹ *
        (2 * γ * ∑ s ∈ Finset.range T,
          ∫ ω, (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar)
            ∂dpgRRMeasure n) := by
    have hint_t : ∀ t : ℕ, Integrable
        (fun ω ↦ P.objective (epochMean P N γ x₀ ω t) - P.objective P.xStar) (dpgRRMeasure n) :=
      fun t ↦ (integrable_objective_epochMean P N γ x₀ t).sub
        (integrable_const (P.objective P.xStar))
    have hint_avg : Integrable
        (fun ω ↦ P.objective (avgOutput P N γ x₀ ω T) - P.objective P.xStar) (dpgRRMeasure n) :=
      (integrable_objective_avgOutput P N γ x₀ T).sub (integrable_const (P.objective P.xStar))
    have hint_sum : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        (P.objective (epochMean P N γ x₀ ω t) - P.objective P.xStar)) (dpgRRMeasure n) :=
      (integrable_finset_sum_real (Finset.Icc 1 T) fun t _ ↦ hint_t t).const_mul (T : ℝ)⁻¹
    have hmono := integral_mono hint_avg hint_sum fun ω ↦ by
      have hj := objective_avgOutput_le hA N γ x₀ ω (by omega : 1 ≤ T)
      have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by simp [Nat.card_Icc]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hT_pos.ne', one_mul]
      linarith
    rw [integral_const_mul, integral_finset_sum_real (Finset.Icc 1 T) fun t _ ↦ hint_t t,
      ← sum_range_succ_eq_sum_Icc (fun t ↦
        ∫ ω, (P.objective (epochMean P N γ x₀ ω t) - P.objective P.xStar) ∂dpgRRMeasure n) T]
      at hmono
    have hcancel : (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
          ∫ ω, (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar) ∂dpgRRMeasure n =
        (2 * γ * (T : ℝ))⁻¹ * (2 * γ * ∑ s ∈ Finset.range T,
          ∫ ω, (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar)
            ∂dpgRRMeasure n) := by field_simp [hγ.ne', hT_pos.ne']
    linarith
  have hfinal_eq : (2 * γ * (T : ℝ))⁻¹ *
      (2 * γ * D0 + ‖agentMean x₀ - P.xStar‖ ^ 2 + B +
        2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0))) =
      D0 / (T : ℝ) +
        (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
          2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0))) /
          (2 * M * Real.sqrt T) := by
    have hdivT : (T : ℝ) / Real.sqrt T = Real.sqrt T := by
      rw [div_eq_iff hsqrtT_pos.ne', Real.mul_self_sqrt hT_pos.le]
    have hmul : 2 * γ * (T : ℝ) = 2 * M * Real.sqrt T := by
      dsimp only [γ]
      calc 2 * (M / Real.sqrt T) * (T : ℝ)
          = (2 * M) * ((T : ℝ) / Real.sqrt T) := by ring
        _ = 2 * M * Real.sqrt T := by rw [hdivT, mul_assoc]
    have hfirst : (2 * γ * (T : ℝ))⁻¹ * (2 * γ * D0) = D0 / (T : ℝ) := by
      field_simp [hγ.ne', hT_pos.ne']
    rw [show 2 * γ * D0 + ‖agentMean x₀ - P.xStar‖ ^ 2 + B +
          2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0)) =
        (2 * γ * D0) + (‖agentMean x₀ - P.xStar‖ ^ 2 + B +
          2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0))) by
        ring,
      mul_add, hfirst, hmul, mul_comm (2 * M * Real.sqrt T)⁻¹, ← div_eq_mul_inv]
  have hrhs_le : 2 * γ * ∑ s ∈ Finset.range T,
      ∫ ω, (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar) ∂dpgRRMeasure n ≤
      2 * γ * D0 + ‖agentMean x₀ - P.xStar‖ ^ 2 + B +
        2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0)) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrtD (by positivity : 0 ≤ 2 * A)
    linarith
  calc ∫ ω, (P.objective (avgOutput P N γ x₀ ω T) - P.objective P.xStar) ∂dpgRRMeasure n
      ≤ (2 * γ * (T : ℝ))⁻¹ *
          (2 * γ * ∑ s ∈ Finset.range T,
            ∫ ω, (P.objective (epochMean P N γ x₀ ω (s + 1)) - P.objective P.xStar)
              ∂dpgRRMeasure n) := havg_int
    _ ≤ (2 * γ * (T : ℝ))⁻¹ *
          (2 * γ * D0 + ‖agentMean x₀ - P.xStar‖ ^ 2 + B +
            2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0))) :=
        mul_le_mul_of_nonneg_left hrhs_le (inv_nonneg.mpr h2γT_pos.le)
    _ = _ := hfinal_eq

/-- Asymptotic `O(1/T + 1/√T)` convergence rate deduced directly from the Bregman variance-reduced
explicit bound `con_theo_bregman_explicit_bound`. -/
theorem con_theo_rate_via_bregman {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {M : ℝ} (hM0 : 0 < M)
    (hM : M ≤ Real.sqrt 6 / (6 * P.L * (n : ℝ)))
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    (fun T : ℕ ↦
        ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
          ∂dpgRRMeasure n)
      =O[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) + 1 / Real.sqrt T) := by
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  set A := conTheoBregmanConstA P N M x₀
  set B := conTheoBregmanConstB P N M x₀
  set D0 := conTheoBregmanConstD P M
  set num := ‖agentMean x₀ - P.xStar‖ ^ 2 + B +
    2 * A * (2 * A + ‖agentMean x₀ - P.xStar‖ + Real.sqrt B + Real.sqrt (2 * M * D0))
  set C1 : ℝ := |D0|
  set C2 : ℝ := |num / (2 * M)|
  rw [isBigO_iff]
  refine ⟨C1 + C2, Filter.eventually_atTop.mpr ⟨2, fun T hT2 ↦ ?_⟩⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have h0 : 0 ≤ ∫ ω, (P.objective (avgOutput P N (M / Real.sqrt T) x₀ ω T) - P.objective P.xStar)
      ∂dpgRRMeasure n :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hA.isMin_xStar (Set.mem_univ _))
  have hle := con_theo_bregman_explicit_bound hA hN hconv hn2 hM0 hM x₀ hT2
  dsimp only at hle
  rw [Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (T : ℝ) + 1 / Real.sqrt T)]
  have h1 : D0 / (T : ℝ) ≤ (C1 + C2) * (1 / (T : ℝ)) := by
    calc D0 / (T : ℝ) = D0 * (1 / (T : ℝ)) := by ring
      _ ≤ |D0| * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self D0) (by positivity)
      _ ≤ (C1 + C2) * (1 / (T : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C1, C2]; linarith [abs_nonneg (num / (2 * M))]) (by positivity)
  have h2 : num / (2 * M * Real.sqrt T) ≤ (C1 + C2) * (1 / Real.sqrt T) := by
    calc num / (2 * M * Real.sqrt T)
        = (num / (2 * M)) * (1 / Real.sqrt T) := by ring
      _ ≤ |num / (2 * M)| * (1 / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ (C1 + C2) * (1 / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C1, C2]; linarith [abs_nonneg D0]) (by positivity)
  linarith

end BregmanVarianceReducedProof

/-! ### 4. Joint instantiation on Example 1 (`example1_convergence`) -/

section Example1Instantiation

/-- End-to-end instantiation of consensus convergence and `O(1/T + 1/√T)` convergence rates (via
both the unconditional and Bregman variance-reduced routes) on the concrete heterogeneous `3`-agent
distributed logistic regression + `ℓ₁` problem `example1Problem` over the genuinely time-varying
communication network `example1Network`, with step-size parameter `M = √6 / 12 = √6 / (6 * L * n)`
and arbitrary initialization `x₀`. -/
theorem example1_convergence (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    let M : ℝ := Real.sqrt 6 / 12
    (∀ γ : ℝ, 0 < γ → ∀ (ω : ℕ → Equiv.Perm (Fin 2)) (j : Fin 3),
      Tendsto (fun t : ℕ ↦
          ‖outerIterates example1Problem example1Network γ x₀ ω t j -
            epochMean example1Problem example1Network γ x₀ ω t‖)
        atTop (𝓝 0)) ∧
    (∀ T : ℕ, 1 ≤ T → ∀ ω : ℕ → Equiv.Perm (Fin 2),
      example1Problem.objective
          (avgOutput example1Problem example1Network (M / Real.sqrt T) x₀ ω T) -
        example1Problem.FStar ≤
          conTheoUncondRateConst example1Problem example1Network M x₀ / Real.sqrt T) ∧
    ((fun T : ℕ ↦
        ∫ ω, (example1Problem.objective
            (avgOutput example1Problem example1Network (M / Real.sqrt T) x₀ ω T) -
          example1Problem.FStar) ∂dpgRRMeasure 2)
      =O[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) + 1 / Real.sqrt T)) ∧
    (∀ T : ℕ, 2 ≤ T →
      ∫ ω, (example1Problem.objective
            (avgOutput example1Problem example1Network (M / Real.sqrt T) x₀ ω T) -
          example1Problem.FStar) ∂dpgRRMeasure 2 ≤
        conTheoBregmanConstD example1Problem M / (T : ℝ) +
          (‖agentMean x₀ - example1Problem.xStar‖ ^ 2 +
              conTheoBregmanConstB example1Problem example1Network M x₀ +
              2 * conTheoBregmanConstA example1Problem example1Network M x₀ *
                (2 * conTheoBregmanConstA example1Problem example1Network M x₀ +
                  ‖agentMean x₀ - example1Problem.xStar‖ +
                  Real.sqrt (conTheoBregmanConstB example1Problem example1Network M x₀) +
                  Real.sqrt (2 * M * conTheoBregmanConstD example1Problem M))) /
            (2 * M * Real.sqrt T)) := by
  intro M
  have hA := assumption1_example1Problem
  have hN := assumption2_example1Network
  have hM0 : 0 < M := by dsimp only [M]; positivity
  have hM : M ≤ Real.sqrt 6 / (6 * example1Problem.L * ((2 : ℕ) : ℝ)) := by
    dsimp only [M]
    rw [example1Problem_def]
    norm_num
  have hFStar := example1Problem_objective_xStar
  refine ⟨fun γ hγ ω j ↦ (con_theo_consensus hA hN hγ x₀ ω).2.2.1 j,
    fun T hT ω ↦ hFStar ▸ (con_theo_pointwise_rate hA hN hM0 hM x₀ ω hT).2,
    (con_theo_rate_of_eq_FStar hA hN hM0 hM hFStar.symm x₀).2,
    fun T hT2 ↦ ?_⟩
  simpa only [hFStar] using con_theo_bregman_explicit_bound hA hN
    example1Problem_sampleAvgFun_convex (by norm_num) hM0 hM x₀ hT2

end Example1Instantiation

end Papers.arxiv_2111_03820
