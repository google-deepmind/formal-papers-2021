module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic

/-!
# Deterministic Lemmas and Integrability API for Practical Adam (`arXiv:2101.05471v2`)

This module proves all deterministic analytical lemmas from Appendices A and E of Chen, Shen, Zou,
and Liu (`arXiv:2101.05471v2`):

1. Harmonic-log partial sum inequality (Lemma `lem5`).
2. Abel's summation by parts (Lemma `lem2-003`).
3. Schedule comparison inequalities for `χ_t` and `α_t` (Lemma `lem2-002`).
4. Exponential product lower bound for `Θ_{(t,i)}` (Lemma `lem2-001`) and its constant-`θ` remark.
5. Closed-form EMA expansions and `m_t^2 ≤ v_t / (C₁ (1 - γ) (1 - θ_t))` (Lemma `lem1-001`).
6. Algebraic step-difference decomposition (Lemma `lem1-002`) and pointwise bounds on `A_t`, `B_t`.
7. Cumulative squared displacement bound (Lemma `lem1-005`).
8. Weighted log-sum bound on normalized gradients (Eq. `2-050` in Lemma `lem1-007`).
9. Quartic square-root inequality (Lemma `4ineq` / `lemma6`).
10. Uniform deterministic trajectory bounds and Bochner integrability lemmas under standard Lean
    axioms.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

variable {d : ℕ}

/-! ### Private Finset, Product, and Geometric Sum Helpers -/

private theorem Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem Ioc_succ_of_le {i n : ℕ} (hin : i ≤ n) :
    Finset.Ioc i (n + 1) = insert (n + 1) (Finset.Ioc i n) := by
  ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

private theorem sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private theorem prod_le_one_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg s f (fun _ => 1) h0 h1

private theorem prod_ge_one_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_nonneg s (fun _ => 1) f (fun _ _ => zero_le_one) h1

private theorem geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
  have h2 : 1 - r ≠ 0 := ne_of_gt hpos
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) hpos.le

private theorem sum_Icc_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, r ^ (t - i) ≤ 1 / (1 - r) := by
  have hsum : ∑ i ∈ Finset.Icc 1 t, r ^ (t - i) = ∑ k ∈ Finset.range t, r ^ k :=
    Finset.sum_bij (fun i _ => t - i)
      (fun i hi => by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ heq => by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun k hk => by
        rw [Finset.mem_range] at hk
        exact ⟨t - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ => rfl)
  rw [hsum]; exact geom_sum_range_le hr0 hr1 t

private theorem sum_Icc_pow_sub_left_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i T : ℕ) :
    ∑ t ∈ Finset.Icc i T, r ^ (t - i) ≤ 1 / (1 - r) := by
  by_cases hiT : i ≤ T
  · have hsum : ∑ t ∈ Finset.Icc i T, r ^ (t - i) = ∑ k ∈ Finset.range (T - i + 1), r ^ k :=
      Finset.sum_bij (fun t _ => t - i)
        (fun t ht => by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
        (fun t₁ ht₁ t₂ ht₂ heq => by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk => by
          rw [Finset.mem_range] at hk
          exact ⟨i + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)
    rw [hsum]; exact geom_sum_range_le hr0 hr1 (T - i + 1)
  · rw [Finset.Icc_eq_empty hiT, Finset.sum_empty]
    exact div_nonneg zero_le_one (sub_pos.mpr hr1).le

/-! ### 1. Lemma `lem5`: Harmonic-Log Partial Sum Inequality (`sample.tex:967-978`) -/

/-- Lemma `lem5` (`sample.tex:967-978`): for `S₀ > 0` and non-negative `s_t`,
`∑_{t=1}^T s_t / (S₀ + ∑_{i=1}^t s_i) ≤ log(S₀ + ∑_{i=1}^T s_i) - log S₀`. -/
theorem sum_div_partialSum_le_log {S₀ : ℝ} (hS₀ : 0 < S₀) (s : ℕ → ℝ)
    (hs : ∀ t ≥ 1, 0 ≤ s t) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, s t / (S₀ + ∑ i ∈ Finset.Icc 1 t, s i) ≤
      Real.log (S₀ + ∑ i ∈ Finset.Icc 1 T, s i) - Real.log S₀ := by
  induction T with
  | zero => simp
  | succ n ih =>
    set S_n := S₀ + ∑ i ∈ Finset.Icc 1 n, s i
    have hSn : 0 < S_n := by
      have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, s i :=
        Finset.sum_nonneg fun i hi => hs i (Finset.mem_Icc.mp hi).1
      linarith
    have hSn1_eq : S₀ + ∑ i ∈ Finset.Icc 1 (n + 1), s i = S_n + s (n + 1) := by
      rw [Icc_one_succ n, Finset.sum_insert (by simp)]; ring
    have hSn1 : 0 < S_n + s (n + 1) := by linarith [hs (n + 1) (Nat.succ_pos n)]
    have hstep : s (n + 1) / (S_n + s (n + 1)) ≤ Real.log (S_n + s (n + 1)) - Real.log S_n := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hSn hSn1)
      rw [Real.log_div (ne_of_gt hSn) (ne_of_gt hSn1)] at hlog
      have hdiv : 1 - S_n / (S_n + s (n + 1)) = s (n + 1) / (S_n + s (n + 1)) := by
        have hne := ne_of_gt hSn1; field_simp; ring
      linarith
    rw [hSn1_eq, Icc_one_succ n, Finset.sum_insert (by simp), hSn1_eq]; linarith

/-! ### 2. Lemma `lem2-003`: Abel's Summation by Parts (`sample.tex:981-993`) -/

/-- Lemma `lem2-003` (`sample.tex:981-993`): Abel's summation by parts identity for `T ≥ 1`. -/
theorem abel_summation_by_parts (u s : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, u t * s t =
      (∑ t ∈ Finset.Icc 1 (T - 1), (u t - u (t + 1)) * (∑ i ∈ Finset.Icc 1 t, s i)) +
        u T * (∑ i ∈ Finset.Icc 1 T, s i) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR : ∑ t ∈ Finset.Icc 1 n, (u t - u (t + 1)) * ∑ i ∈ Finset.Icc 1 t, s i =
        (u n - u (n + 1)) * ∑ i ∈ Finset.Icc 1 n, s i +
          ∑ t ∈ Finset.Icc 1 (n - 1), (u t - u (t + 1)) * ∑ i ∈ Finset.Icc 1 t, s i := by
      conv_lhs => rw [hIcc]
      exact Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)
    rw [Icc_one_succ n, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel, hR,
      Finset.sum_insert (by simp)]
    ring

/-! ### 3. Lemma `lem2-002`: Schedule Comparison Inequalities (`sample.tex:996-1013`) -/

/-- Lemma `lem2-002`, part 1 (`sample.tex:996-1007`): `χ_t ≤ C₀ χ_i` for `1 ≤ i ≤ t`. -/
theorem chiSeq_le_mul_of_le {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    chiSeq α θ t ≤ C₀ * chiSeq α θ i :=
  le_trans (hR.chi_le_mul_a t (le_trans hi hit))
    (mul_le_mul_of_nonneg_left (le_trans (hR.a_antitone hi hit) (hR.a_le_chi i hi)) hR.C₀_pos.le)

/-- Lemma `lem2-002`, part 2 (`sample.tex:996-1013`): `α_t ≤ C₀ α_i` for `1 ≤ i ≤ t`. -/
theorem alpha_le_mul_of_le {α β θ : ℕ → ℝ} {βMax θLim C₀ : ℝ} {a : ℕ → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    α t ≤ C₀ * α i := by
  have ht : 1 ≤ t := le_trans hi hit
  have h1t : 0 < Real.sqrt (1 - θ t) := Real.sqrt_pos.mpr (sub_pos.mpr (hR.theta_lt_one t ht))
  have h1i : 0 < Real.sqrt (1 - θ i) := Real.sqrt_pos.mpr (sub_pos.mpr (hR.theta_lt_one i hi))
  rw [show α t = chiSeq α θ t * Real.sqrt (1 - θ t) by
        rw [chiSeq_def, div_mul_cancel₀ _ (ne_of_gt h1t)],
      show α i = chiSeq α θ i * Real.sqrt (1 - θ i) by
        rw [chiSeq_def, div_mul_cancel₀ _ (ne_of_gt h1i)], ← mul_assoc]
  exact mul_le_mul (chiSeq_le_mul_of_le hR hi hit)
    (Real.sqrt_le_sqrt (by linarith [hR.theta_mono hi hit])) h1t.le
    (mul_nonneg hR.C₀_pos.le (hR.chi_pos hi).le)

/-! ### 4. Lemma `lem2-001`: Product Comparison for `Θ_{(t,i)}` (`sample.tex:1020-1036`) -/

/-- Lemma `lem2-001` (`sample.tex:1020-1032`): `C₁ (θ')^{t - i} ≤ Θ_{(t, i)}` for `i ≤ t`. -/
theorem thetaProd_ge_constC1_mul_pow {θ : ℕ → ℝ} {βMax θ' : ℝ} {N : ℕ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hC : ThetaCutoff θ βMax θ' N) {i t : ℕ} (hit : i ≤ t) :
    constC1 θ θ' N * θ' ^ (t - i) ≤ thetaProd θ t i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hit
  rw [Nat.add_sub_cancel_left]
  have hθ'_pos : 0 < θ' := hC.theta'_pos
  have hdiv_eq : thetaProd θ (i + k) i / θ' ^ k = ∏ j ∈ Finset.Ioc i (i + k), (θ j / θ') := by
    rw [thetaProd_def, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ioc,
      Nat.add_sub_cancel_left]
  rw [← le_div_iff₀ (pow_pos hθ'_pos k), hdiv_eq]
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ioc i (i + k)) (fun j => j ≤ N)]
  have hhi : 1 ≤ ∏ j ∈ (Finset.Ioc i (i + k)).filter (fun j => ¬j ≤ N), (θ j / θ') :=
    prod_ge_one_of_mem _ _ fun j hj =>
      (one_le_div hθ'_pos).mpr (hC.ge_above j (Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2))
  have hsub : (Finset.Ioc i (i + k)).filter (fun j => j ≤ N) ⊆ Finset.Icc 1 N := by
    intro j hj; rw [Finset.mem_filter, Finset.mem_Ioc] at hj; rw [Finset.mem_Icc]; omega
  have hlo : constC1 θ θ' N ≤ ∏ j ∈ (Finset.Ioc i (i + k)).filter (fun j => j ≤ N), (θ j / θ') := by
    rw [constC1_def, ← Finset.prod_sdiff hsub]
    have hsdiff_le := prod_le_one_of_mem
      (Finset.Icc 1 N \ (Finset.Ioc i (i + k)).filter (fun j => j ≤ N)) (fun j => θ j / θ')
      (fun j hj => (div_pos (hθ0 j (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1) hθ'_pos).le)
      (fun j hj => (div_le_one hθ'_pos).mpr (hC.le_below j (Finset.mem_sdiff.mp hj).1))
    have hfilt_nn := Finset.prod_nonneg (s := (Finset.Ioc i (i + k)).filter (fun j => j ≤ N))
      (f := fun j => θ j / θ') fun j hj =>
        (div_pos (hθ0 j (Finset.mem_Icc.mp (hsub hj)).1) hθ'_pos).le
    nlinarith
  nlinarith [hC.constC1_pos hθ0]

/-- Remark after Lemma `lem2-001` (`sample.tex:1034-1036`): constant `θ` satisfies `ThetaCutoff`
with `θ' = θ` and `N = 0` (so `C₁ = 1`). -/
theorem thetaCutoff_const {θVal βMax : ℝ} (hβ : βMax ^ 2 < θVal) :
    ThetaCutoff (fun _ => θVal) βMax θVal 0 :=
  ⟨hβ, lt_of_le_of_lt (sq_nonneg _) hβ, by simp, fun _ _ => le_rfl⟩

/-! ### 5. Closed-Form EMA Expansions and Lemma `lem1-001` (`sample.tex:1041-1081`) -/

/-- Closed-form expansion of `adamM` (`sample.tex:1051`). -/
theorem adamM_eq_sum (β : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    adamM β g t k = ∑ i ∈ Finset.Icc 1 t, betaProd β t i * (1 - β i) * g i k := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [adamM_succ, ih, Icc_one_succ n, Finset.sum_insert (by simp), betaProd_self, one_mul,
      Finset.mul_sum]
    have hterm : ∑ i ∈ Finset.Icc 1 n, β (n + 1) * (betaProd β n i * (1 - β i) * g i k) =
        ∑ i ∈ Finset.Icc 1 n, betaProd β (n + 1) i * (1 - β i) * g i k :=
      Finset.sum_congr rfl fun i hi => by
        rw [show betaProd β (n + 1) i = β (n + 1) * betaProd β n i by
          rw [betaProd_def, betaProd_def, Ioc_succ_of_le (Finset.mem_Icc.mp hi).2,
            Finset.prod_insert (by simp)]]; ring
    rw [hterm]; ring

/-- Closed-form expansion of `adamV` (`sample.tex:1055`). -/
theorem adamV_eq_sum (θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    adamV θ ε g t k =
      thetaProd θ t 0 * ε +
        ∑ i ∈ Finset.Icc 1 t, thetaProd θ t i * (1 - θ i) * (g i k) ^ 2 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [adamV_succ, ih, Icc_one_succ n, Finset.sum_insert (by simp), thetaProd_self, one_mul,
      mul_add, Finset.mul_sum]
    have htp0 : thetaProd θ (n + 1) 0 = θ (n + 1) * thetaProd θ n 0 := by
      rw [thetaProd_def, thetaProd_def, Ioc_succ_of_le (Nat.zero_le n),
        Finset.prod_insert (by simp)]
    have hterm : ∑ i ∈ Finset.Icc 1 n, θ (n + 1) * (thetaProd θ n i * (1 - θ i) * (g i k) ^ 2) =
        ∑ i ∈ Finset.Icc 1 n, thetaProd θ (n + 1) i * (1 - θ i) * (g i k) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [show thetaProd θ (n + 1) i = θ (n + 1) * thetaProd θ n i by
          rw [thetaProd_def, thetaProd_def, Ioc_succ_of_le (Finset.mem_Icc.mp hi).2,
            Finset.prod_insert (by simp)]]; ring
    rw [htp0, hterm]; ring

/-- Monotonicity along the EMA decay: `Θ_{(t,i)} v_{i,k} ≤ v_{t,k}` for `i ≤ t`
(`sample.tex:1403`). -/
theorem adamV_ge_thetaProd_mul_adamV {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {i t : ℕ} (hit : i ≤ t) (k : Fin d) :
    thetaProd θ t i * adamV θ ε g i k ≤ adamV θ ε g t k := by
  induction t, hit using Nat.le_induction with
  | base => simp
  | succ n hin ih =>
    rw [show thetaProd θ (n + 1) i = θ (n + 1) * thetaProd θ n i by
      rw [thetaProd_def, thetaProd_def, Ioc_succ_of_le hin, Finset.prod_insert (by simp)],
      mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ih (hθ0 (n + 1) (Nat.succ_pos n)).le)
      (adamV_ge_theta_mul_prev hθ1 g n k)

/-- Geometric upper bound `B_{(t,i)} ≤ βMax^{t - i}` for `i ≤ t` (`sample.tex:1067`). -/
theorem betaProd_le_pow {β : ℕ → ℝ} {βMax : ℝ}
    (hβ0 : ∀ j ≥ 1, 0 ≤ β j) (hβ : ∀ j ≥ 1, β j ≤ βMax) {i t : ℕ} (hit : i ≤ t) :
    betaProd β t i ≤ βMax ^ (t - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hit
  rw [Nat.add_sub_cancel_left, betaProd_def]
  calc ∏ j ∈ Finset.Ioc i (i + k), β j ≤ ∏ _j ∈ Finset.Ioc i (i + k), βMax :=
        prod_le_prod_nonneg _ _ _
          (fun j hj => hβ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1))
          (fun j hj => hβ j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1))
    _ = βMax ^ k := by rw [Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]

private theorem betaProd_nonneg {β : ℕ → ℝ} (hβ0 : ∀ j ≥ 1, 0 ≤ β j) (t i : ℕ) :
    0 ≤ betaProd β t i := by
  rw [betaProd_def]
  exact Finset.prod_nonneg fun j hj => hβ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)

private theorem thetaProd_pos {θ : ℕ → ℝ} (hθ0 : ∀ j ≥ 1, 0 < θ j) (t i : ℕ) :
    0 < thetaProd θ t i := by
  rw [thetaProd_def]
  exact Finset.prod_pos fun j hj => hθ0 j (Nat.one_le_of_lt (Finset.mem_Ioc.mp hj).1)

/-- Lemma `lem1-001` (`sample.tex:1041-1081`): coordinatewise second-moment domination
`m_{t,k}^2 ≤ (C₁ (1 - γ) (1 - θ_t))⁻¹ v_{t,k}` for `t ≥ 1`. -/
theorem adamM_sq_le_adamV {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ}
    {N : ℕ} (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    (adamM β g t k) ^ 2 ≤
      (1 / (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t))) * adamV θ ε g t k := by
  let u : ℕ → ℝ := fun i =>
    (1 - β i) * betaProd β t i / Real.sqrt ((1 - θ i) * thetaProd θ t i)
  let w : ℕ → ℝ := fun i => Real.sqrt ((1 - θ i) * thetaProd θ t i) * g i k
  have hm_eq : adamM β g t k = ∑ i ∈ Finset.Icc 1 t, u i * w i := by
    rw [adamM_eq_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne := ne_of_gt <| Real.sqrt_pos.mpr <|
      mul_pos (sub_pos.mpr (hR.theta_lt_one i (Finset.mem_Icc.mp hi).1))
        (thetaProd_pos hR.theta_pos t i)
    dsimp only [u, w]; field_simp
  have hcs : (adamM β g t k) ^ 2 ≤
      (∑ i ∈ Finset.Icc 1 t, (u i) ^ 2) * (∑ i ∈ Finset.Icc 1 t, (w i) ^ 2) := by
    rw [hm_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 t) u w
  have hw_le : ∑ i ∈ Finset.Icc 1 t, (w i) ^ 2 ≤ adamV θ ε g t k := by
    rw [adamV_eq_sum]
    have hsum_eq : ∑ i ∈ Finset.Icc 1 t, (w i) ^ 2 =
        ∑ i ∈ Finset.Icc 1 t, thetaProd θ t i * (1 - θ i) * (g i k) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        dsimp only [w]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg
          (sub_pos.mpr (hR.theta_lt_one i (Finset.mem_Icc.mp hi).1)).le
          (thetaProd_pos hR.theta_pos t i).le)]; ring
    rw [hsum_eq]; linarith [mul_nonneg (thetaProd_pos hR.theta_pos t 0).le hε.le]
  have hC1_pos := hC.constC1_pos hR.theta_pos
  have h1mt_pos := sub_pos.mpr (hR.theta_lt_one t ht)
  have hγ1 := hC.gammaVal_lt_one
  have hu_le : ∑ i ∈ Finset.Icc 1 t, (u i) ^ 2 ≤
      1 / (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t)) := by
    have hterm : ∀ i ∈ Finset.Icc 1 t,
        (u i) ^ 2 ≤ (1 / (constC1 θ θ' N * (1 - θ t))) * (gammaVal βMax θ') ^ (t - i) := by
      intro i hi
      obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi
      have h1mi : 0 < 1 - θ i := sub_pos.mpr (hR.theta_lt_one i hi1)
      have hpow_pos : 0 < θ' ^ (t - i) := pow_pos hC.theta'_pos (t - i)
      have hnum : (1 - β i) ^ 2 * (betaProd β t i) ^ 2 ≤ (βMax ^ 2) ^ (t - i) := by
        have h1 : (betaProd β t i) ^ 2 ≤ (βMax ^ 2) ^ (t - i) := by
          rw [← pow_mul, mul_comm 2, pow_mul]
          nlinarith [betaProd_nonneg hR.beta_nonneg t i,
            betaProd_le_pow hR.beta_nonneg hR.beta_le hit]
        have h1b : (1 - β i) ^ 2 ≤ 1 := by
          nlinarith [hR.beta_nonneg i hi1, lt_of_le_of_lt (hR.beta_le i hi1) hR.betaMax_lt_one]
        nlinarith [sq_nonneg (betaProd β t i)]
      have hden_ge : constC1 θ θ' N * (1 - θ t) * θ' ^ (t - i) ≤ (1 - θ i) * thetaProd θ t i := by
        rw [show constC1 θ θ' N * (1 - θ t) * θ' ^ (t - i) =
            (1 - θ t) * (constC1 θ θ' N * θ' ^ (t - i)) by ring]
        exact mul_le_mul (by linarith [hR.theta_mono hi1 hit])
          (thetaProd_ge_constC1_mul_pow hR.theta_pos hC hit)
          (mul_nonneg hC1_pos.le hpow_pos.le) h1mi.le
      dsimp only [u]
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg h1mi.le (thetaProd_pos hR.theta_pos t i).le)]
      calc (1 - β i) ^ 2 * (betaProd β t i) ^ 2 / ((1 - θ i) * thetaProd θ t i)
          ≤ (βMax ^ 2) ^ (t - i) / (constC1 θ θ' N * (1 - θ t) * θ' ^ (t - i)) :=
            div_le_div₀ (pow_nonneg (sq_nonneg _) _) hnum
              (mul_pos (mul_pos hC1_pos h1mt_pos) hpow_pos) hden_ge
        _ = (1 / (constC1 θ θ' N * (1 - θ t))) * (gammaVal βMax θ') ^ (t - i) := by
            rw [gammaVal_def, div_pow]
            have h1 := ne_of_gt hC1_pos; have h2 := ne_of_gt h1mt_pos; have h3 := ne_of_gt hpow_pos
            field_simp
    calc ∑ i ∈ Finset.Icc 1 t, (u i) ^ 2
        ≤ (1 / (constC1 θ θ' N * (1 - θ t))) *
            ∑ i ∈ Finset.Icc 1 t, (gammaVal βMax θ') ^ (t - i) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (1 / (constC1 θ θ' N * (1 - θ t))) * (1 / (1 - gammaVal βMax θ')) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_sub_le hC.gammaVal_nonneg hγ1 t)
            (div_nonneg zero_le_one (mul_pos hC1_pos h1mt_pos).le)
      _ = 1 / (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t)) := by
          have h1 := ne_of_gt hC1_pos; have h2 := ne_of_gt h1mt_pos
          have h3 := ne_of_gt (sub_pos.mpr hγ1); field_simp
  exact le_trans hcs <| le_trans
    (mul_le_mul_of_nonneg_right hu_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left hw_le
      (div_nonneg zero_le_one (mul_pos (mul_pos hC1_pos (sub_pos.mpr hγ1)) h1mt_pos).le))

/-- Corollary of Lemma `lem1-001` (`sample.tex:1269`):
`|m_{t,k}| / √v_{t,k} ≤ 1 / √(C₁ (1 - γ) (1 - θ_t))` for `t ≥ 1`. -/
theorem abs_adamM_div_sqrt_adamV_le {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ}
    {N : ℕ} (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    |adamM β g t k| / Real.sqrt (adamV θ ε g t k) ≤
      1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t)) := by
  have hv_pos := adamV_pos hR.theta_pos hR.theta_lt_one hε g t k
  have hdiv : (adamM β g t k) ^ 2 / adamV θ ε g t k ≤
      1 / (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t)) :=
    (div_le_iff₀ hv_pos).mpr (adamM_sq_le_adamV hR hC hε g ht k)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

/-- Predecessor form of Lemma `lem1-001` (`sample.tex:1269`), valid for all `t ≥ 1`. -/
theorem abs_adamM_prev_div_sqrt_adamV_prev_le {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ}
    {a : ℕ → ℝ} {N : ℕ} (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    |adamM β g (t - 1) k| / Real.sqrt (adamV θ ε g (t - 1) k) ≤
      1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t)) := by
  have hC1γ : 0 < constC1 θ θ' N * (1 - gammaVal βMax θ') :=
    mul_pos (hC.constC1_pos hR.theta_pos) (sub_pos.mpr hC.gammaVal_lt_one)
  have hden_pos : 0 < constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t) :=
    mul_pos hC1γ (sub_pos.mpr (hR.theta_lt_one t ht))
  by_cases ht1 : t = 1
  · subst ht1; simp only [Nat.sub_self, adamM_zero, abs_zero, zero_div]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · have hprev : 1 ≤ t - 1 := by omega
    refine le_trans (abs_adamM_div_sqrt_adamV_le hR hC hε g hprev k) ?_
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hden_pos)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (by linarith [hR.theta_mono hprev (Nat.sub_le t 1)]) hC1γ.le))

/-! ### 6. Lemma `lem1-002`: Algebraic Step-Difference Decomposition (`sample.tex:1091-1152`) -/

/-- First auxiliary coefficient `A_t` of Lemma `lem1-002` (`sample.tex:1103`). -/
def lem1_002_A (β_t m_prev g_t v_t v_prev vHat_t θ_t : ℝ) : ℝ :=
  β_t * m_prev / (Real.sqrt v_t + Real.sqrt (θ_t * v_prev)) +
    (1 - β_t) * g_t / (Real.sqrt v_t + Real.sqrt vHat_t)

theorem lem1_002_A_def (β_t m_prev g_t v_t v_prev vHat_t θ_t : ℝ) :
    lem1_002_A β_t m_prev g_t v_t v_prev vHat_t θ_t =
      β_t * m_prev / (Real.sqrt v_t + Real.sqrt (θ_t * v_prev)) +
        (1 - β_t) * g_t / (Real.sqrt v_t + Real.sqrt vHat_t) := by rfl

/-- Second auxiliary coefficient `B_t` of Lemma `lem1-002` (`sample.tex:1105-1106`). -/
def lem1_002_B (β_t m_prev g_t δ_t v_t v_prev vHat_t θ_t : ℝ) : ℝ :=
  (β_t * m_prev / Real.sqrt (θ_t * v_prev)) *
      (Real.sqrt (1 - θ_t) * g_t / (Real.sqrt v_t + Real.sqrt (θ_t * v_prev))) *
      (Real.sqrt (1 - θ_t) * δ_t / (Real.sqrt vHat_t + Real.sqrt (θ_t * v_prev))) -
    (1 - β_t) * δ_t / (Real.sqrt v_t + Real.sqrt vHat_t)

theorem lem1_002_B_def (β_t m_prev g_t δ_t v_t v_prev vHat_t θ_t : ℝ) :
    lem1_002_B β_t m_prev g_t δ_t v_t v_prev vHat_t θ_t =
      (β_t * m_prev / Real.sqrt (θ_t * v_prev)) *
          (Real.sqrt (1 - θ_t) * g_t / (Real.sqrt v_t + Real.sqrt (θ_t * v_prev))) *
          (Real.sqrt (1 - θ_t) * δ_t / (Real.sqrt vHat_t + Real.sqrt (θ_t * v_prev))) -
        (1 - β_t) * δ_t / (Real.sqrt v_t + Real.sqrt vHat_t) := by rfl

/-- Lemma `lem1-002` (`sample.tex:1091-1152`), coordinatewise algebraic identity Eq. (`1-008`). -/
theorem lem1_002_coord_identity
    {α_t α_prev β_t θ_t m_prev v_prev g_t δ_t : ℝ}
    (hα_prev : α_prev ≠ 0) (hθ0 : 0 < θ_t) (hθ1 : θ_t < 1) (hv_prev : 0 < v_prev) :
    let v_t := θ_t * v_prev + (1 - θ_t) * g_t ^ 2
    let vHat_t := θ_t * v_prev + (1 - θ_t) * δ_t ^ 2
    let m_t := β_t * m_prev + (1 - β_t) * g_t
    let Δ_t := -(α_t * m_t / Real.sqrt v_t)
    let Δ_prev := -(α_prev * m_prev / Real.sqrt v_prev)
    let ηHat_t := α_t / Real.sqrt vHat_t
    Δ_t - (β_t * α_t / (Real.sqrt θ_t * α_prev)) * Δ_prev =
      -(1 - β_t) * ηHat_t * g_t +
        ηHat_t * g_t * ((1 - θ_t) * g_t / Real.sqrt v_t) *
          lem1_002_A β_t m_prev g_t v_t v_prev vHat_t θ_t +
        ηHat_t * δ_t * ((1 - θ_t) * g_t / Real.sqrt v_t) *
          lem1_002_B β_t m_prev g_t δ_t v_t v_prev vHat_t θ_t := by
  intro v_t vHat_t m_t Δ_t Δ_prev ηHat_t
  have h1θ : 0 < 1 - θ_t := sub_pos.mpr hθ1
  have hθv : 0 < θ_t * v_prev := mul_pos hθ0 hv_prev
  have hvt : 0 < v_t := by dsimp only [v_t]; nlinarith [sq_nonneg g_t]
  have hvhat : 0 < vHat_t := by dsimp only [vHat_t]; nlinarith [sq_nonneg δ_t]
  have hinv : ∀ {a b : ℝ}, 0 < a → 0 < b →
      1 / Real.sqrt a - 1 / Real.sqrt b =
        (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    intro a b ha hb
    have h1 := ne_of_gt (Real.sqrt_pos.mpr ha); have h2 := ne_of_gt (Real.sqrt_pos.mpr hb)
    have h3 := ne_of_gt (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))
    rw [show b - a = Real.sqrt b ^ 2 - Real.sqrt a ^ 2 by
      rw [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]]; field_simp; ring
  have hsθ := ne_of_gt (Real.sqrt_pos.mpr hθ0); have hsvp := ne_of_gt (Real.sqrt_pos.mpr hv_prev)
  have hsv := ne_of_gt (Real.sqrt_pos.mpr hvt); have hsh := ne_of_gt (Real.sqrt_pos.mpr hvhat)
  have hsθv := ne_of_gt (Real.sqrt_pos.mpr hθv)
  have hsum1 := ne_of_gt (add_pos (Real.sqrt_pos.mpr hvt) (Real.sqrt_pos.mpr hθv))
  have hsum2 := ne_of_gt (add_pos (Real.sqrt_pos.mpr hvt) (Real.sqrt_pos.mpr hvhat))
  have hsum3 := ne_of_gt (add_pos (Real.sqrt_pos.mpr hvhat) (Real.sqrt_pos.mpr hθv))
  have hlhs : Δ_t - (β_t * α_t / (Real.sqrt θ_t * α_prev)) * Δ_prev =
      -((1 - β_t) * α_t * g_t / Real.sqrt v_t) +
        β_t * α_t * m_prev * (1 / Real.sqrt (θ_t * v_prev) - 1 / Real.sqrt v_t) := by
    dsimp only [Δ_t, Δ_prev, m_t]; rw [Real.sqrt_mul hθ0.le v_prev]; field_simp; ring
  have hI : (1 - β_t) * α_t * g_t / Real.sqrt v_t =
      (1 - β_t) * ηHat_t * g_t +
        (1 - β_t) * α_t * g_t * (1 / Real.sqrt v_t - 1 / Real.sqrt vHat_t) := by
    dsimp only [ηHat_t]; field_simp; ring
  have hII : β_t * α_t * m_prev * (1 / Real.sqrt (θ_t * v_prev) - 1 / Real.sqrt v_t) =
      β_t * α_t * m_prev * ((v_t - θ_t * v_prev) /
        (Real.sqrt v_t * Real.sqrt vHat_t * (Real.sqrt v_t + Real.sqrt (θ_t * v_prev)))) +
      β_t * α_t * m_prev * ((v_t - θ_t * v_prev) /
        (Real.sqrt v_t * (Real.sqrt v_t + Real.sqrt (θ_t * v_prev)))) *
          (1 / Real.sqrt (θ_t * v_prev) - 1 / Real.sqrt vHat_t) := by
    rw [hinv hθv hvt]; field_simp; ring
  rw [hlhs, hI, hinv hvt hvhat, hII, hinv hθv hvhat, lem1_002_A_def, lem1_002_B_def]
  dsimp only [ηHat_t, v_t, vHat_t]; field_simp
  ring_nf; simp only [Real.sq_sqrt h1θ.le]; ring

/-- Step `t = 1` identity (`sample.tex:1378`, when `m_0 = 0`). -/
theorem lem1_002_coord_identity_step_one
    {α_t β_t θ_t v_prev g_t δ_t : ℝ}
    (hθ0 : 0 < θ_t) (hθ1 : θ_t < 1) (hv_prev : 0 < v_prev) :
    let v_t := θ_t * v_prev + (1 - θ_t) * g_t ^ 2
    let vHat_t := θ_t * v_prev + (1 - θ_t) * δ_t ^ 2
    let ηHat_t := α_t / Real.sqrt vHat_t;
    -((1 - β_t) * α_t * g_t / Real.sqrt v_t) =
      -(1 - β_t) * ηHat_t * g_t +
        ηHat_t * g_t * ((1 - θ_t) * g_t / Real.sqrt v_t) *
          ((1 - β_t) * g_t / (Real.sqrt v_t + Real.sqrt vHat_t)) -
        ηHat_t * δ_t * ((1 - θ_t) * g_t / Real.sqrt v_t) *
          ((1 - β_t) * δ_t / (Real.sqrt v_t + Real.sqrt vHat_t)) := by
  have hid := lem1_002_coord_identity (α_t := α_t) (α_prev := 1) (β_t := β_t)
    (θ_t := θ_t) (m_prev := 0) (v_prev := v_prev) (g_t := g_t) (δ_t := δ_t)
    one_ne_zero hθ0 hθ1 hv_prev
  dsimp only at hid ⊢
  rw [lem1_002_A_def, lem1_002_B_def] at hid
  simp only [mul_zero, zero_add, zero_div, neg_zero, zero_mul, zero_sub] at hid
  linear_combination hid

/-- Stochastic instantiation of Lemma `lem1-002` on `deltaSeq`, `vHatSeq`, `etaHatSeq`
for `t ≥ 2`. -/
theorem lem1_002_stoch_identity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    {α β θ : ℕ → ℝ} {ε : ℝ}
    (hα : ∀ t ≥ 1, 0 < α t) (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 2 ≤ t) (ω : Ω) (k : Fin d) :
    deltaSeq α β θ ε g t ω k -
        (β t * α t / (Real.sqrt (θ t) * α (t - 1))) * deltaSeq α β θ ε g (t - 1) ω k =
      -(1 - β t) * etaHatSeq ℱ μ α θ ε g t ω k * g t ω k +
        etaHatSeq ℱ μ α θ ε g t ω k * g t ω k *
          ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) *
          lem1_002_A (β t) (mSeq β g (t - 1) ω k) (g t ω k) (vSeq θ ε g t ω k)
            (vSeq θ ε g (t - 1) ω k) (vHatSeq ℱ μ θ ε g t ω k) (θ t) +
        etaHatSeq ℱ μ α θ ε g t ω k * deltaCoordSeq ℱ μ g t ω k *
          ((1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k)) *
          lem1_002_B (β t) (mSeq β g (t - 1) ω k) (g t ω k) (deltaCoordSeq ℱ μ g t ω k)
            (vSeq θ ε g t ω k) (vSeq θ ε g (t - 1) ω k) (vHatSeq ℱ μ θ ε g t ω k) (θ t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hsucc : 1 ≤ m + 1 := Nat.succ_pos m
  have hδsq : (deltaCoordSeq ℱ μ g (m + 1) ω k) ^ 2 = deltaSqSeq ℱ μ g (m + 1) ω k := by
    rw [deltaCoordSeq_apply, deltaSqSeq_apply]
    exact Real.sq_sqrt (le_max_left (0 : ℝ) _)
  have hid := lem1_002_coord_identity
    (α_t := α (m + 1)) (α_prev := α m) (β_t := β (m + 1)) (θ_t := θ (m + 1))
    (m_prev := mSeq β g m ω k) (v_prev := vSeq θ ε g m ω k)
    (g_t := g (m + 1) ω k) (δ_t := deltaCoordSeq ℱ μ g (m + 1) ω k)
    (ne_of_gt (hα m hm1)) (hθ0 (m + 1) hsucc) (hθ1 (m + 1) hsucc)
    (vSeq_pos hθ0 hθ1 hε g m ω k)
  simpa only [Nat.add_sub_cancel, deltaSeq_apply, vSeq_succ, mSeq_succ, vHatSeq_apply,
    etaHatSeq_apply, hδsq] using hid

/-- Stochastic instantiation of the `t = 1` identity (`sample.tex:1378`). -/
theorem lem1_002_stoch_identity_one {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    {α β θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (k : Fin d) :
    deltaSeq α β θ ε g 1 ω k =
      -(1 - β 1) * etaHatSeq ℱ μ α θ ε g 1 ω k * g 1 ω k +
        etaHatSeq ℱ μ α θ ε g 1 ω k * g 1 ω k *
          ((1 - θ 1) * g 1 ω k / Real.sqrt (vSeq θ ε g 1 ω k)) *
          ((1 - β 1) * g 1 ω k /
            (Real.sqrt (vSeq θ ε g 1 ω k) + Real.sqrt (vHatSeq ℱ μ θ ε g 1 ω k))) -
        etaHatSeq ℱ μ α θ ε g 1 ω k * deltaCoordSeq ℱ μ g 1 ω k *
          ((1 - θ 1) * g 1 ω k / Real.sqrt (vSeq θ ε g 1 ω k)) *
          ((1 - β 1) * deltaCoordSeq ℱ μ g 1 ω k /
            (Real.sqrt (vSeq θ ε g 1 ω k) + Real.sqrt (vHatSeq ℱ μ θ ε g 1 ω k))) := by
  have hδsq : (deltaCoordSeq ℱ μ g 1 ω k) ^ 2 = deltaSqSeq ℱ μ g 1 ω k := by
    rw [deltaCoordSeq_apply, deltaSqSeq_apply]
    exact Real.sq_sqrt (le_max_left (0 : ℝ) _)
  have hid := lem1_002_coord_identity_step_one
    (α_t := α 1) (β_t := β 1) (θ_t := θ 1) (v_prev := vSeq θ ε g 0 ω k)
    (g_t := g 1 ω k) (δ_t := deltaCoordSeq ℱ μ g 1 ω k)
    (hθ0 1 le_rfl) (hθ1 1 le_rfl) (vSeq_pos hθ0 hθ1 hε g 0 ω k)
  have hv1 : vSeq θ ε g 1 ω k = θ 1 * vSeq θ ε g 0 ω k + (1 - θ 1) * (g 1 ω k) ^ 2 :=
    vSeq_succ θ ε g 0 ω k
  have hm1 : mSeq β g 1 ω k = (1 - β 1) * g 1 ω k := by
    have := mSeq_succ β g 0 ω k; rw [mSeq_zero] at this; linarith
  have hlhs : deltaSeq α β θ ε g 1 ω k =
      -((1 - β 1) * α 1 * g 1 ω k / Real.sqrt (vSeq θ ε g 1 ω k)) := by
    rw [deltaSeq_apply, hm1]; ring
  rw [hlhs]
  simpa only [hv1, vHatSeq_apply, etaHatSeq_apply, Nat.sub_self, hδsq] using hid

private theorem beta_div_one_sub_le {β_t βMax : ℝ} (hβ : β_t ≤ βMax) (hβMax : βMax < 1) :
    β_t / (1 - β_t) ≤ βMax / (1 - βMax) := by
  rw [div_le_div_iff₀ (by linarith) (sub_pos.mpr hβMax)]
  nlinarith

private theorem abs_g_div_sqrt_adamV_le {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    |g t k| / Real.sqrt (adamV θ ε g t k) ≤ 1 / Real.sqrt (1 - θ t) := by
  have h1θ : 0 < 1 - θ t := sub_pos.mpr (hθ1 t ht)
  have hv_pos := adamV_pos hθ0 hθ1 hε g t k
  have hsq : Real.sqrt (1 - θ t) * |g t k| ≤ Real.sqrt (adamV θ ε g t k) := by
    calc Real.sqrt (1 - θ t) * |g t k| = Real.sqrt ((1 - θ t) * (g t k) ^ 2) := by
          rw [Real.sqrt_mul h1θ.le, Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (adamV θ ε g t k) :=
          Real.sqrt_le_sqrt (adamV_ge_one_sub_theta_mul_sq hθ0 hθ1 hε g ht k)
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hv_pos) (Real.sqrt_pos.mpr h1θ)]
  linarith

private theorem abs_beta_mPrev_div_sqrt_le {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ}
    {N : ℕ} (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hε : 0 < ε) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    β t * |adamM β g (t - 1) k| / Real.sqrt (θ t * adamV θ ε g (t - 1) k) ≤
      (βMax / (1 - βMax)) / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * θ 1) *
        ((1 - β t) / Real.sqrt (1 - θ t)) := by
  have hβ0 := hR.beta_nonneg t ht
  have h1β : 0 < 1 - β t := by linarith [hR.beta_le t ht, hR.betaMax_lt_one]
  have hC1γ : 0 < constC1 θ θ' N * (1 - gammaVal βMax θ') :=
    mul_pos (hC.constC1_pos hR.theta_pos) (sub_pos.mpr hC.gammaVal_lt_one)
  have hratio : β t ≤ (βMax / (1 - βMax)) * (1 - β t) := by
    have := mul_le_mul_of_nonneg_right (beta_div_one_sub_le (hR.beta_le t ht) hR.betaMax_lt_one)
      h1β.le
    rwa [div_mul_cancel₀ _ (ne_of_gt h1β)] at this
  have hinv_θ : 1 / Real.sqrt (θ t) ≤ 1 / Real.sqrt (θ 1) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hR.theta_pos 1 le_rfl))
      (Real.sqrt_le_sqrt (hR.theta_mono le_rfl ht))
  have hbm_nn : 0 ≤ (βMax / (1 - βMax)) * (1 - β t) :=
    mul_nonneg (div_nonneg hR.betaMax_nonneg (sub_pos.mpr hR.betaMax_lt_one).le) h1β.le
  calc
    β t * |adamM β g (t - 1) k| / Real.sqrt (θ t * adamV θ ε g (t - 1) k)
        = β t * (1 / Real.sqrt (θ t)) *
            (|adamM β g (t - 1) k| / Real.sqrt (adamV θ ε g (t - 1) k)) := by
      rw [Real.sqrt_mul (hR.theta_pos t ht).le]; ring
    _ ≤ ((βMax / (1 - βMax)) * (1 - β t)) * (1 / Real.sqrt (θ 1)) *
          (1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t))) :=
      mul_le_mul
        (mul_le_mul hratio hinv_θ (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hbm_nn)
        (abs_adamM_prev_div_sqrt_adamV_prev_le hR hC hε g ht k)
        (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hbm_nn (div_nonneg zero_le_one (Real.sqrt_nonneg _)))
    _ = (βMax / (1 - βMax)) / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * θ 1) *
          ((1 - β t) / Real.sqrt (1 - θ t)) := by
      rw [Real.sqrt_mul hC1γ.le (1 - θ t), Real.sqrt_mul hC1γ.le (θ 1)]; ring

/-- Pointwise bound `|A_t| ≤ C₂' (1 - β_t) / √(1 - θ_t)` (`sample.tex:1280`). -/
theorem abs_lem1_002_A_le {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ} {N : ℕ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) (δ : ℝ) :
    let v_prev := adamV θ ε g (t - 1) k
    let vHat_t := θ t * v_prev + (1 - θ t) * δ ^ 2
    |lem1_002_A (β t) (adamM β g (t - 1) k) (g t k) (adamV θ ε g t k) v_prev vHat_t (θ t)| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) /
        Real.sqrt (1 - θ t) := by
  intro v_prev vHat_t
  rw [lem1_002_A_def]
  have hβ0 := hR.beta_nonneg t ht
  have h1β : 0 < 1 - β t := by linarith [hR.beta_le t ht, hR.betaMax_lt_one]
  have hvp_pos := adamV_pos hR.theta_pos hR.theta_lt_one hε g (t - 1) k
  have hvt_pos := adamV_pos hR.theta_pos hR.theta_lt_one hε g t k
  have hterm1 : |β t * adamM β g (t - 1) k /
      (Real.sqrt (adamV θ ε g t k) + Real.sqrt (θ t * v_prev))| ≤
      (βMax / (1 - βMax)) / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * θ 1) *
        ((1 - β t) / Real.sqrt (1 - θ t)) := by
    have hdp := Real.sqrt_pos.mpr (mul_pos (hR.theta_pos t ht) hvp_pos)
    have hdl : Real.sqrt (θ t * v_prev) ≤ Real.sqrt (adamV θ ε g t k) + Real.sqrt (θ t * v_prev) :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    rw [abs_div, abs_mul, abs_of_nonneg hβ0, abs_of_pos (lt_of_lt_of_le hdp hdl)]
    exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hβ0 (abs_nonneg _)) hdp hdl)
      (abs_beta_mPrev_div_sqrt_le hR hC hε g ht k)
  have hterm2 : |(1 - β t) * g t k / (Real.sqrt (adamV θ ε g t k) + Real.sqrt vHat_t)| ≤
      (1 - β t) / Real.sqrt (1 - θ t) := by
    have hdp := Real.sqrt_pos.mpr hvt_pos
    have hdl : Real.sqrt (adamV θ ε g t k) ≤ Real.sqrt (adamV θ ε g t k) + Real.sqrt vHat_t :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos h1β, abs_of_pos (lt_of_lt_of_le hdp hdl)]
    calc (1 - β t) * |g t k| / (Real.sqrt (adamV θ ε g t k) + Real.sqrt vHat_t)
        ≤ (1 - β t) * (|g t k| / Real.sqrt (adamV θ ε g t k)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_left (mul_nonneg h1β.le (abs_nonneg _))
            hdp hdl
      _ ≤ (1 - β t) * (1 / Real.sqrt (1 - θ t)) :=
          mul_le_mul_of_nonneg_left (abs_g_div_sqrt_adamV_le hR.theta_pos hR.theta_lt_one hε g ht k)
            h1β.le
      _ = (1 - β t) / Real.sqrt (1 - θ t) := by ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) /
          Real.sqrt (1 - θ t) := by rw [constC2'_def]; ring

/-- Pointwise bound `|B_t| ≤ C₂' (1 - β_t) / √(1 - θ_t)` (`sample.tex:1328`). -/
theorem abs_lem1_002_B_le {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ} {N : ℕ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) {δ : ℝ} (hδ : 0 ≤ δ) :
    let v_prev := adamV θ ε g (t - 1) k
    let vHat_t := θ t * v_prev + (1 - θ t) * δ ^ 2
    |lem1_002_B (β t) (adamM β g (t - 1) k) (g t k) δ (adamV θ ε g t k) v_prev vHat_t (θ t)| ≤
      constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) /
        Real.sqrt (1 - θ t) := by
  intro v_prev vHat_t
  rw [lem1_002_B_def]
  have hβ0 := hR.beta_nonneg t ht
  have h1β : 0 < 1 - β t := by linarith [hR.beta_le t ht, hR.betaMax_lt_one]
  have h1θt : 0 < 1 - θ t := sub_pos.mpr (hR.theta_lt_one t ht)
  have hvp_pos := adamV_pos hR.theta_pos hR.theta_lt_one hε g (t - 1) k
  have hvt_pos := adamV_pos hR.theta_pos hR.theta_lt_one hε g t k
  have hvh_pos : 0 < vHat_t := by dsimp only [vHat_t]; nlinarith [hR.theta_pos t ht, sq_nonneg δ]
  have hg_le : Real.sqrt (1 - θ t) * |g t k| ≤ Real.sqrt (adamV θ ε g t k) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul h1θt.le]
    exact Real.sqrt_le_sqrt (adamV_ge_one_sub_theta_mul_sq hR.theta_pos hR.theta_lt_one hε g ht k)
  have hδ_le : Real.sqrt (1 - θ t) * δ ≤ Real.sqrt vHat_t := by
    rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul h1θt.le]
    exact Real.sqrt_le_sqrt (by dsimp only [vHat_t]; nlinarith [hR.theta_pos t ht])
  have hf1 : |Real.sqrt (1 - θ t) * g t k /
      (Real.sqrt (adamV θ ε g t k) + Real.sqrt (θ t * v_prev))| ≤ 1 := by
    have hdl : Real.sqrt (adamV θ ε g t k) ≤
        Real.sqrt (adamV θ ε g t k) + Real.sqrt (θ t * v_prev) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hvt_pos) hdl)]
    exact (div_le_one (lt_of_lt_of_le (Real.sqrt_pos.mpr hvt_pos) hdl)).mpr (le_trans hg_le hdl)
  have hf2 : |Real.sqrt (1 - θ t) * δ / (Real.sqrt vHat_t + Real.sqrt (θ t * v_prev))| ≤ 1 := by
    have hdl : Real.sqrt vHat_t ≤ Real.sqrt vHat_t + Real.sqrt (θ t * v_prev) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    rw [abs_div, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ),
      abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hvh_pos) hdl)]
    exact (div_le_one (lt_of_lt_of_le (Real.sqrt_pos.mpr hvh_pos) hdl)).mpr (le_trans hδ_le hdl)
  have hlead : |β t * adamM β g (t - 1) k / Real.sqrt (θ t * v_prev)| ≤
      (βMax / (1 - βMax)) / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * θ 1) *
        ((1 - β t) / Real.sqrt (1 - θ t)) := by
    rw [abs_div, abs_mul, abs_of_nonneg hβ0,
      abs_of_pos (Real.sqrt_pos.mpr (mul_pos (hR.theta_pos t ht) hvp_pos))]
    exact abs_beta_mPrev_div_sqrt_le hR hC hε g ht k
  have hterm1 :
      |(β t * adamM β g (t - 1) k / Real.sqrt (θ t * v_prev)) *
          (Real.sqrt (1 - θ t) * g t k /
            (Real.sqrt (adamV θ ε g t k) + Real.sqrt (θ t * v_prev))) *
          (Real.sqrt (1 - θ t) * δ / (Real.sqrt vHat_t + Real.sqrt (θ t * v_prev)))| ≤
        (βMax / (1 - βMax)) / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * θ 1) *
          ((1 - β t) / Real.sqrt (1 - θ t)) := by
    rw [abs_mul, abs_mul]
    have h12 := mul_le_mul_of_nonneg_left hf1
      (abs_nonneg (β t * adamM β g (t - 1) k / Real.sqrt (θ t * v_prev)))
    rw [mul_one] at h12
    have h123 := mul_le_mul h12 hf2 (abs_nonneg _) (abs_nonneg _)
    rw [mul_one] at h123; exact le_trans h123 hlead
  have hterm2 : |(1 - β t) * δ / (Real.sqrt (adamV θ ε g t k) + Real.sqrt vHat_t)| ≤
      (1 - β t) / Real.sqrt (1 - θ t) := by
    have hdp := Real.sqrt_pos.mpr hvh_pos
    have hdl : Real.sqrt vHat_t ≤ Real.sqrt (adamV θ ε g t k) + Real.sqrt vHat_t :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    rw [abs_div, abs_of_nonneg (mul_nonneg h1β.le hδ), abs_of_pos (lt_of_lt_of_le hdp hdl)]
    have hδ_div : δ / Real.sqrt vHat_t ≤ 1 / Real.sqrt (1 - θ t) := by
      rw [div_le_div_iff₀ hdp (Real.sqrt_pos.mpr h1θt)]; linarith
    calc (1 - β t) * δ / (Real.sqrt (adamV θ ε g t k) + Real.sqrt vHat_t)
        ≤ (1 - β t) * (δ / Real.sqrt vHat_t) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_left (mul_nonneg h1β.le hδ) hdp hdl
      _ ≤ (1 - β t) * (1 / Real.sqrt (1 - θ t)) := mul_le_mul_of_nonneg_left hδ_div h1β.le
      _ = (1 - β t) / Real.sqrt (1 - θ t) := by ring
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = constC2' βMax (constC1 θ θ' N) (gammaVal βMax θ') (θ 1) * (1 - β t) /
          Real.sqrt (1 - θ t) := by rw [constC2'_def]; ring

/-! ### 7. Lemma `lem1-005`: Cumulative Squared Displacement Bound (`sample.tex:1395-1462`) -/

/-- Lemma `lem1-005` (`sample.tex:1395-1462`):
`∑_{t=1}^T ‖Δ_t‖^2 ≤ (C₀^2 χ_1 / (C₁ (1 - √γ)^2)) ∑_{t=1}^T χ_t ‖√(1-θ_t) g_t / √v_t‖^2`. -/
theorem sum_norm_adamDelta_sq_le {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ}
    {a : ℕ → ℝ} {N : ℕ} (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ‖adamDelta α β θ ε g t‖ ^ 2 ≤
      C₀ ^ 2 * chiSeq α θ 1 / (constC1 θ θ' N * (1 - Real.sqrt (gammaVal βMax θ')) ^ 2) *
        ∑ t ∈ Finset.Icc 1 T, chiSeq α θ t * ‖normalizedGrad θ ε g t‖ ^ 2 := by
  set C₁ := constC1 θ θ' N
  set γ := gammaVal βMax θ'
  have hC1_pos : 0 < C₁ := hC.constC1_pos hR.theta_pos
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsγ1 : Real.sqrt γ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hC.gammaVal_nonneg hC.gammaVal_lt_one
  have h1sγ : 0 < 1 - Real.sqrt γ := sub_pos.mpr hsγ1
  have hsγ_eq : βMax / Real.sqrt θ' = Real.sqrt γ := by
    rw [show γ = βMax ^ 2 / θ' from gammaVal_def βMax θ',
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.betaMax_nonneg]
  have hstep_t : ∀ t ∈ Finset.Icc 1 T, ‖adamDelta α β θ ε g t‖ ^ 2 ≤
      C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ)) *
        ∑ i ∈ Finset.Icc 1 t,
          Real.sqrt γ ^ (t - i) * (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hcoord : ∀ k : Fin d, (adamDelta α β θ ε g t k) ^ 2 ≤
        chiSeq α θ t ^ 2 / (C₁ * (1 - Real.sqrt γ)) *
          ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * (normalizedGrad θ ε g i k) ^ 2 := by
      intro k
      have hm_bound : |adamM β g t k| ≤ ∑ i ∈ Finset.Icc 1 t, βMax ^ (t - i) * |g i k| := by
        rw [adamM_eq_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
        obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi
        have hbp0 := betaProd_nonneg hR.beta_nonneg t i
        rw [abs_mul, abs_mul, abs_of_nonneg hbp0,
          abs_of_nonneg (by linarith [hR.beta_le i hi1, hR.betaMax_lt_one] : 0 ≤ 1 - β i)]
        refine mul_le_mul_of_nonneg_right
          (le_trans ?_ (betaProd_le_pow hR.beta_nonneg hR.beta_le hit)) (abs_nonneg _)
        simpa using mul_le_mul_of_nonneg_left
          (by linarith [hR.beta_nonneg i hi1] : 1 - β i ≤ 1) hbp0
      have hdelta_abs : |adamDelta α β θ ε g t k| ≤ chiSeq α θ t / Real.sqrt C₁ *
          ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k| := by
        rw [adamDelta_apply, abs_neg, abs_div, abs_mul, abs_of_pos (hR.alpha_pos t ht1),
          abs_of_pos (Real.sqrt_pos.mpr (adamV_pos hR.theta_pos hR.theta_lt_one hε g t k))]
        rw [show α t = chiSeq α θ t * Real.sqrt (1 - θ t) by
          rw [chiSeq_def, div_mul_cancel₀ _
            (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hR.theta_lt_one t ht1))))],
          mul_div_assoc, mul_assoc]
        have hinner : Real.sqrt (1 - θ t) * (|adamM β g t k| / Real.sqrt (adamV θ ε g t k)) ≤
            (1 / Real.sqrt C₁) *
              ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k| := by
          refine le_trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hm_bound (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) ?_
          rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi
          have hvi_pos := adamV_pos hR.theta_pos hR.theta_lt_one hε g i k
          have hv_ge : C₁ * θ' ^ (t - i) * adamV θ ε g i k ≤ adamV θ ε g t k :=
            le_trans (mul_le_mul_of_nonneg_right
              (thetaProd_ge_constC1_mul_pow hR.theta_pos hC hit) hvi_pos.le)
              (adamV_ge_thetaProd_mul_adamV hR.theta_pos hR.theta_lt_one g hit k)
          have hsqrt_v : Real.sqrt C₁ * Real.sqrt θ' ^ (t - i) * Real.sqrt (adamV θ ε g i k) ≤
              Real.sqrt (adamV θ ε g t k) := by
            rw [← sqrt_pow_nonneg hC.theta'_pos.le, ← Real.sqrt_mul hC1_pos.le,
              ← Real.sqrt_mul (mul_nonneg hC1_pos.le (pow_nonneg hC.theta'_pos.le _))]
            exact Real.sqrt_le_sqrt hv_ge
          have hden_pos : 0 < Real.sqrt C₁ * Real.sqrt θ' ^ (t - i) * Real.sqrt (adamV θ ε g i k) :=
            mul_pos (mul_pos (Real.sqrt_pos.mpr hC1_pos)
              (pow_pos (Real.sqrt_pos.mpr hC.theta'_pos) _)) (Real.sqrt_pos.mpr hvi_pos)
          have hng : |normalizedGrad θ ε g i k| =
              Real.sqrt (1 - θ i) * |g i k| / Real.sqrt (adamV θ ε g i k) := by
            rw [normalizedGrad_apply, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_pos (Real.sqrt_pos.mpr hvi_pos)]
          calc Real.sqrt (1 - θ t) * (βMax ^ (t - i) * |g i k| / Real.sqrt (adamV θ ε g t k))
              ≤ Real.sqrt (1 - θ i) * (βMax ^ (t - i) * |g i k| /
                  (Real.sqrt C₁ * Real.sqrt θ' ^ (t - i) * Real.sqrt (adamV θ ε g i k))) :=
                mul_le_mul (Real.sqrt_le_sqrt (by linarith [hR.theta_mono hi1 hit]))
                  (div_le_div_of_nonneg_left
                    (mul_nonneg (pow_nonneg hR.betaMax_nonneg _) (abs_nonneg _)) hden_pos hsqrt_v)
                  (div_nonneg (mul_nonneg (pow_nonneg hR.betaMax_nonneg _) (abs_nonneg _))
                    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
            _ = (1 / Real.sqrt C₁) * (Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k|) := by
                rw [← hsγ_eq, div_pow, hng]; ring
        calc _ ≤ chiSeq α θ t * ((1 / Real.sqrt C₁) *
              ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k|) :=
              mul_le_mul_of_nonneg_left hinner (hR.chi_pos ht1).le
          _ = _ := by ring
      have hsq_sum :
          (∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k|) ^ 2 ≤
          (1 / (1 - Real.sqrt γ)) *
            ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * (normalizedGrad θ ε g i k) ^ 2 := by
        let p : ℕ → ℝ := fun i => Real.sqrt (Real.sqrt γ ^ (t - i))
        let q : ℕ → ℝ := fun i => Real.sqrt (Real.sqrt γ ^ (t - i)) * |normalizedGrad θ ε g i k|
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 t) p q
        rw [show ∑ i ∈ Finset.Icc 1 t, p i * q i =
            ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k| from
            Finset.sum_congr rfl fun i _ => by
              dsimp only [p, q]; rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hsγ0 _)],
          show ∑ i ∈ Finset.Icc 1 t, (p i) ^ 2 = ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) from
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (pow_nonneg hsγ0 _),
          show ∑ i ∈ Finset.Icc 1 t, (q i) ^ 2 =
            ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * (normalizedGrad θ ε g i k) ^ 2 from
            Finset.sum_congr rfl fun i _ => by
              dsimp only [q]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hsγ0 _), sq_abs]] at hcs
        exact le_trans hcs (mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_le hsγ0 hsγ1 t)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hsγ0 _) (sq_nonneg _)))
      rw [← sq_abs (adamDelta α β θ ε g t k)]
      calc |adamDelta α β θ ε g t k| ^ 2
          ≤ (chiSeq α θ t ^ 2 / C₁) *
              (∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * |normalizedGrad θ ε g i k|) ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg _) hdelta_abs 2
            rwa [mul_pow, div_pow, Real.sq_sqrt hC1_pos.le] at h
        _ ≤ (chiSeq α θ t ^ 2 / C₁) * ((1 / (1 - Real.sqrt γ)) *
              ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * (normalizedGrad θ ε g i k) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_sum (div_nonneg (sq_nonneg _) hC1_pos.le)
        _ = chiSeq α θ t ^ 2 / (C₁ * (1 - Real.sqrt γ)) *
              ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * (normalizedGrad θ ε g i k) ^ 2 := by
            have h1 := ne_of_gt hC1_pos; have h2 := ne_of_gt h1sγ; field_simp
    have hnorm_sq : ‖adamDelta α β θ ε g t‖ ^ 2 ≤ chiSeq α θ t ^ 2 / (C₁ * (1 - Real.sqrt γ)) *
        ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * ‖normalizedGrad θ ε g i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖adamDelta α β θ ε g t k‖ ^ 2
          ≤ ∑ k : Fin d, chiSeq α θ t ^ 2 / (C₁ * (1 - Real.sqrt γ)) *
              ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * (normalizedGrad θ ε g i k) ^ 2 :=
            Finset.sum_le_sum fun k _ => by simpa only [Real.norm_eq_abs, sq_abs] using hcoord k
        _ = chiSeq α θ t ^ 2 / (C₁ * (1 - Real.sqrt γ)) *
              ∑ i ∈ Finset.Icc 1 t, Real.sqrt γ ^ (t - i) * ‖normalizedGrad θ ε g i‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
            congr 1; exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    refine le_trans hnorm_sq ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi
    have hchi_sq : chiSeq α θ t ^ 2 ≤ C₀ ^ 2 * chiSeq α θ 1 * chiSeq α θ i := by
      nlinarith [chiSeq_le_mul_of_le hR le_rfl ht1, chiSeq_le_mul_of_le hR hi1 hit,
        (hR.chi_pos ht1).le, mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le]
    calc chiSeq α θ t ^ 2 / (C₁ * (1 - Real.sqrt γ)) *
            (Real.sqrt γ ^ (t - i) * ‖normalizedGrad θ ε g i‖ ^ 2)
        ≤ (C₀ ^ 2 * chiSeq α θ 1 * chiSeq α θ i / (C₁ * (1 - Real.sqrt γ))) *
            (Real.sqrt γ ^ (t - i) * ‖normalizedGrad θ ε g i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hchi_sq (mul_pos hC1_pos h1sγ).le)
            (mul_nonneg (pow_nonneg hsγ0 _) (sq_nonneg _))
      _ = C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ)) *
            (Real.sqrt γ ^ (t - i) * (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2)) := by ring
  have hswap : ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t,
        Real.sqrt γ ^ (t - i) * (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2) =
      ∑ i ∈ Finset.Icc 1 T, (∑ t ∈ Finset.Icc i T, Real.sqrt γ ^ (t - i)) *
        (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2) := by
    classical
    trans ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 T,
        if i ≤ t then Real.sqrt γ ^ (t - i) * (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2) else 0
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htT := (Finset.mem_Icc.mp ht).2; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        (fun _ _ => rfl)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := (Finset.mem_Icc.mp hi).1; rw [← Finset.sum_filter, Finset.sum_mul]
      exact Finset.sum_congr (by ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
        (fun _ _ => rfl)
  have hpref_nn : 0 ≤ C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (hR.chi_pos le_rfl).le) (mul_pos hC1_pos h1sγ).le
  calc ∑ t ∈ Finset.Icc 1 T, ‖adamDelta α β θ ε g t‖ ^ 2
      ≤ C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ)) *
          ∑ i ∈ Finset.Icc 1 T, (∑ t ∈ Finset.Icc i T, Real.sqrt γ ^ (t - i)) *
            (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2) := by
        rw [← hswap, Finset.mul_sum]; exact Finset.sum_le_sum hstep_t
    _ ≤ C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ)) *
          ∑ i ∈ Finset.Icc 1 T, (1 / (1 - Real.sqrt γ)) *
            (chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_left_le hsγ0 hsγ1 i T)
            (mul_nonneg (hR.chi_pos (Finset.mem_Icc.mp hi).1).le (sq_nonneg _))) hpref_nn
    _ = C₀ ^ 2 * chiSeq α θ 1 / (C₁ * (1 - Real.sqrt γ) ^ 2) *
          ∑ i ∈ Finset.Icc 1 T, chiSeq α θ i * ‖normalizedGrad θ ε g i‖ ^ 2 := by
        rw [← Finset.mul_sum]; have h1 := ne_of_gt hC1_pos; have h2 := ne_of_gt h1sγ; field_simp

/-! ### 8. Weighted Log-Sum Bound (`sample.tex:1572-1614`, Eq. `2-050`) -/

theorem cumWeight_succ (θ : ℕ → ℝ) (t : ℕ) :
    cumWeight θ (t + 1) = cumWeight θ t * (θ (t + 1))⁻¹ := by
  rw [cumWeight_def, cumWeight_def, Icc_one_succ t, Finset.prod_insert (by simp)]; ring

theorem cumWeight_pos {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t) (t : ℕ) : 0 < cumWeight θ t := by
  rw [cumWeight_def]; exact Finset.prod_pos fun i hi => inv_pos.mpr (hθ0 i (Finset.mem_Icc.mp hi).1)

theorem stepWeight_eq_sub {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t) {t : ℕ} (ht : 1 ≤ t) :
    stepWeight θ t = cumWeight θ t - cumWeight θ (t - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel, stepWeight_def, cumWeight_succ]
  have hne := ne_of_gt (hθ0 (n + 1) (Nat.succ_pos n)); field_simp

theorem stepWeight_nonneg {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1)
    {t : ℕ} (ht : 1 ≤ t) : 0 ≤ stepWeight θ t := by
  rw [stepWeight_def]; exact mul_nonneg (sub_pos.mpr (hθ1 t ht)).le (cumWeight_pos hθ0 t).le

/-- Telescope identity `∑_{i=1}^t w_i = W_t - 1` (`sample.tex:1572`). -/
theorem sum_stepWeight_eq {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, stepWeight θ i = cumWeight θ t - 1 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ n, Finset.sum_insert (by simp), ih,
      stepWeight_eq_sub hθ0 (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]; ring

/-- Weighted second-moment identity `W_t v_{t,k} = ε + ∑_{i=1}^t w_i g_{i,k}^2`
(`sample.tex:1580`). -/
theorem cumWeight_mul_adamV_eq {θ : ℕ → ℝ} (hθ0 : ∀ t ≥ 1, 0 < θ t) (ε : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    cumWeight θ t * adamV θ ε g t k =
      ε + ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * (g i k) ^ 2 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ n, Finset.sum_insert (by simp), adamV_succ]
    have hθW : cumWeight θ (n + 1) * θ (n + 1) = cumWeight θ n := by
      rw [cumWeight_succ]; have hne := ne_of_gt (hθ0 (n + 1) (Nat.succ_pos n)); field_simp
    have hsw : cumWeight θ (n + 1) * (1 - θ (n + 1)) = stepWeight θ (n + 1) := by
      rw [stepWeight_def]; ring
    linear_combination ih + adamV θ ε g n k * hθW + (g (n + 1) k) ^ 2 * hsw

/-- Pointwise log-sum bound Eq. (`2-050`) (`sample.tex:1572-1614`):
`∑_{i=1}^t ‖√(1-θ_i) g_i / √v_i‖^2 ≤ d log(1 + (ε d)⁻¹ ∑_{i=1}^t w_i ‖g_i‖^2)`. -/
theorem sum_norm_normalizedGrad_sq_le_log (hd : 1 ≤ d) {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, ‖normalizedGrad θ ε g i‖ ^ 2 ≤
      (d : ℝ) * Real.log (1 + (ε * d)⁻¹ * ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ‖g i‖ ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hnorm_eq : ∑ i ∈ Finset.Icc 1 t, ‖normalizedGrad θ ε g i‖ ^ 2 =
      ∑ k : Fin d, ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * (g i k) ^ 2 /
        (ε + ∑ j ∈ Finset.Icc 1 i, stepWeight θ j * (g j k) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs, normalizedGrad_apply, div_pow, mul_pow,
      Real.sq_sqrt (sub_pos.mpr (hθ1 i (Finset.mem_Icc.mp hi).1)).le,
      Real.sq_sqrt (adamV_pos hθ0 hθ1 hε g i k).le,
      ← cumWeight_mul_adamV_eq hθ0 ε g i k, stepWeight_def]
    have hW := ne_of_gt (cumWeight_pos hθ0 i)
    have hv := ne_of_gt (adamV_pos hθ0 hθ1 hε g i k)
    field_simp
  let z : Fin d → ℝ := fun k => 1 + ε⁻¹ * ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * (g i k) ^ 2
  have hsk_nn : ∀ k : Fin d, 0 ≤ ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * (g i k) ^ 2 := fun k =>
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (stepWeight_nonneg hθ0 hθ1 (Finset.mem_Icc.mp hi).1) (sq_nonneg _)
  have hz_pos : ∀ k : Fin d, 0 < z k := fun k => by
    dsimp only [z]; linarith [mul_nonneg (inv_nonneg.mpr hε.le) (hsk_nn k)]
  have hlog_sum : ∑ i ∈ Finset.Icc 1 t, ‖normalizedGrad θ ε g i‖ ^ 2 ≤
      ∑ k : Fin d, Real.log (z k) := by
    rw [hnorm_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlem := sum_div_partialSum_le_log hε (fun i => stepWeight θ i * (g i k) ^ 2)
      (fun i hi => mul_nonneg (stepWeight_nonneg hθ0 hθ1 hi) (sq_nonneg _)) t
    have hlog_eq : Real.log (ε + ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * (g i k) ^ 2) - Real.log ε =
        Real.log (z k) := by
      rw [← Real.log_div (ne_of_gt (by linarith [hsk_nn k])) (ne_of_gt hε)]
      congr 1; dsimp only [z]; have hε_ne := ne_of_gt hε; field_simp
    rwa [hlog_eq] at hlem
  set zAvg : ℝ := 1 + (ε * d)⁻¹ * ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ‖g i‖ ^ 2
  have hzAvg_eq : ∑ k : Fin d, z k = (d : ℝ) * zAvg := by
    have hsum_z : ∑ k : Fin d, z k =
        (d : ℝ) + ε⁻¹ * ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ‖g i‖ ^ 2 := by
      dsimp only [z]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_comm]
      congr 2; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      congr 1; exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_z]; dsimp only [zAvg]; have h1 := ne_of_gt hε; have h2 := ne_of_gt hd_pos; field_simp
  have hzAvg_pos : 0 < zAvg := by
    have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, stepWeight θ i * ‖g i‖ ^ 2 :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (stepWeight_nonneg hθ0 hθ1 (Finset.mem_Icc.mp hi).1) (sq_nonneg _)
    dsimp only [zAvg]; linarith [mul_nonneg (inv_nonneg.mpr (mul_pos hε hd_pos).le) hnn]
  have hdiff : ∑ k : Fin d, (Real.log (z k) - Real.log zAvg) ≤ 0 := by
    calc ∑ k : Fin d, (Real.log (z k) - Real.log zAvg)
        = ∑ k : Fin d, Real.log (z k / zAvg) :=
          Finset.sum_congr rfl fun k _ =>
            (Real.log_div (ne_of_gt (hz_pos k)) (ne_of_gt hzAvg_pos)).symm
      _ ≤ ∑ k : Fin d, (z k / zAvg - 1) :=
          Finset.sum_le_sum fun k _ => Real.log_le_sub_one_of_pos (div_pos (hz_pos k) hzAvg_pos)
      _ = (∑ k : Fin d, z k) / zAvg - (d : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = 0 := by rw [hzAvg_eq, mul_div_cancel_right₀ _ (ne_of_gt hzAvg_pos), sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hdiff
  linarith

/-! ### 9. Lemma `4ineq` / `lemma6`: Quartic Square-Root Inequality (`sample.tex:2059-2091`) -/

/-- Lemma `4ineq` / `lemma6` (`sample.tex:654-662, 2059-2091`):
if `x ≥ 0` and `x^2 ≤ (A + B x)(C + D √x)` with `A, B, C, D ≥ 0`, then
`x ≤ (4 B D)^2 + 4 B C + (4 A D)^{2/3} + √(4 A C)`. -/
theorem quartic_sqrt_ineq {x A B C D : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hineq : x ^ 2 ≤ (A + B * x) * (C + D * Real.sqrt x)) :
    x ≤ (4 * B * D) ^ 2 + 4 * B * C + (4 * A * D) ^ ((2 : ℝ) / 3) + Real.sqrt (4 * A * C) := by
  have ht1 : 0 ≤ (4 * B * D) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ 4 * B * C := by positivity
  have ht3 : 0 ≤ (4 * A * D) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have ht4 : 0 ≤ Real.sqrt (4 * A * C) := Real.sqrt_nonneg _
  rcases le_or_gt x 0 with hx0 | hxpos
  · linarith [le_antisymm hx0 hx]
  · by_cases h1 : A ≤ B * x <;> by_cases h2 : C ≤ D * Real.sqrt x
    · have hbd : x ^ 2 ≤ 4 * B * D * (x * Real.sqrt x) := by
        linarith [mul_le_mul (by linarith : A + B * x ≤ 2 * (B * x))
          (by linarith : C + D * Real.sqrt x ≤ 2 * (D * Real.sqrt x))
          (by positivity) (by positivity)]
      have hsq : Real.sqrt x ≤ 4 * B * D := by
        have hxsx : 0 < x * Real.sqrt x := mul_pos hxpos (Real.sqrt_pos.mpr hxpos)
        nlinarith [Real.mul_self_sqrt hx]
      linarith [show x ≤ (4 * B * D) ^ 2 by
        rw [← Real.sq_sqrt hx]; exact pow_le_pow_left₀ (Real.sqrt_nonneg x) hsq 2]
    · push Not at h2
      have hbc : x ^ 2 ≤ 4 * B * C * x := by
        linarith [mul_le_mul (by linarith : A + B * x ≤ 2 * (B * x))
          (by linarith : C + D * Real.sqrt x ≤ 2 * C) (by positivity) (by positivity)]
      nlinarith
    · push Not at h1
      have had : x ^ 2 ≤ (4 * A * D) * Real.sqrt x := by
        linarith [mul_le_mul (by linarith : A + B * x ≤ 2 * A)
          (by linarith : C + D * Real.sqrt x ≤ 2 * (D * Real.sqrt x))
          (by positivity) (by positivity)]
      have hcube : x ^ 3 ≤ (4 * A * D) ^ 2 := by
        have hsq4 := pow_le_pow_left₀ (sq_nonneg x) had 2
        rw [mul_pow, Real.sq_sqrt hx] at hsq4; nlinarith
      have hxle : x ≤ (4 * A * D) ^ ((2 : ℝ) / 3) := by
        have hnn : 0 ≤ 4 * A * D := by positivity
        have hrp := Real.rpow_le_rpow (pow_nonneg hx 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast,
          ← Real.rpow_mul hnn] at hrp
        norm_num at hrp; exact hrp
      linarith
    · push Not at h1 h2
      have hac : x ^ 2 ≤ 4 * A * C := by
        linarith [mul_le_mul (by linarith : A + B * x ≤ 2 * A)
          (by linarith : C + D * Real.sqrt x ≤ 2 * C) (by positivity) (by positivity)]
      linarith [show x ≤ Real.sqrt (4 * A * C) by
        rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt hac]

/-- `Real.rpow` form of Lemma `4ineq` / `lemma6`, matching `miniBatchBoundF`. -/
theorem quartic_sqrt_ineq_rpow {x A B C D : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hineq : x ^ 2 ≤ (A + B * x) * (C + D * Real.sqrt x)) :
    x ≤ (4 * A * C) ^ ((1 : ℝ) / 2) + (4 * A * D) ^ ((2 : ℝ) / 3) +
      4 * B * C + (4 * B * D) ^ 2 := by
  have h := quartic_sqrt_ineq hx hA hB hC hD hineq; rw [Real.sqrt_eq_rpow] at h; linarith

/-! ### 10. Uniform Trajectory Bounds and Automatic Integrability API -/

/-- Step-0 displacement vanishes: `Δ_0 = 0`. -/
@[simp]
theorem adamDelta_zero (α β θ : ℕ → ℝ) (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamDelta α β θ ε g 0 = 0 := by ext k; simp [adamDelta_apply]

/-- Uniform pointwise bound `‖√(1-θ_t) g_t / √v_t‖^2 ≤ d` independent of `g`. -/
theorem norm_normalizedGrad_sq_le_dim {θ : ℕ → ℝ} {ε : ℝ}
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    ‖normalizedGrad θ ε g t‖ ^ 2 ≤ (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ k : Fin d, ‖normalizedGrad θ ε g t k‖ ^ 2 ≤ ∑ _k : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => by
          rw [Real.norm_eq_abs, sq_abs, normalizedGrad_apply, div_pow, mul_pow,
            Real.sq_sqrt (sub_pos.mpr (hθ1 t ht)).le, Real.sq_sqrt (adamV_pos hθ0 hθ1 hε g t k).le]
          exact (div_le_one (adamV_pos hθ0 hθ1 hε g t k)).mpr
            (adamV_ge_one_sub_theta_mul_sq hθ0 hθ1 hε g ht k)
    _ = (d : ℝ) := by simp

/-- Uniform deterministic bound on `‖Δ_t‖` independent of `g` and `t`. -/
theorem norm_adamDelta_le_const {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ} {N : ℕ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖adamDelta α β θ ε g t‖ ≤
      Real.sqrt d * (C₀ * chiSeq α θ 1 /
        Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))) := by
  have hC1γ : 0 < constC1 θ θ' N * (1 - gammaVal βMax θ') :=
    mul_pos (hC.constC1_pos hR.theta_pos) (sub_pos.mpr hC.gammaVal_lt_one)
  set B := C₀ * chiSeq α θ 1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))
  have hB_nn : 0 ≤ B :=
    div_nonneg (mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le) (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [adamDelta_zero, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hB_nn
  · have hcoord : ∀ k : Fin d, ‖adamDelta α β θ ε g t k‖ ^ 2 ≤ B ^ 2 := fun k => by
      have habs : |adamDelta α β θ ε g t k| ≤ B := by
        rw [adamDelta_apply, abs_neg, abs_div, abs_mul, abs_of_pos (hR.alpha_pos t ht),
          abs_of_pos (Real.sqrt_pos.mpr (adamV_pos hR.theta_pos hR.theta_lt_one hε g t k)),
          mul_div_assoc]
        calc α t * (|adamM β g t k| / Real.sqrt (adamV θ ε g t k))
            ≤ α t * (1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ') * (1 - θ t))) :=
              mul_le_mul_of_nonneg_left (abs_adamM_div_sqrt_adamV_le hR hC hε g ht k)
                (hR.alpha_pos t ht).le
          _ = chiSeq α θ t / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')) := by
              rw [chiSeq_def, Real.sqrt_mul hC1γ.le (1 - θ t)]; ring
          _ ≤ B :=
              div_le_div_of_nonneg_right (chiSeq_le_mul_of_le hR le_rfl ht) (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq : ‖adamDelta α β θ ε g t‖ ^ 2 ≤ (Real.sqrt d * B) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact le_trans (Finset.sum_le_sum fun k _ => hcoord k) (by simp)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hB_nn)] at hsqrt

/-- Uniform deterministic bound on `‖x_t - x₁‖` independent of `g`, for `t ≥ 1`. -/
theorem norm_adamX_sub_le_const {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε : ℝ} {a : ℕ → ℝ} {N : ℕ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    ‖adamX α β θ ε x₁ g t - x₁‖ ≤
      (t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
        Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))) := by
  set D := Real.sqrt d * (C₀ * chiSeq α θ 1 /
    Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))
  have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le) (Real.sqrt_nonneg _))
  induction t, ht using Nat.le_induction with
  | base => rw [adamX_one, sub_self, norm_zero]; simpa using hD_nn
  | succ n hn ih =>
    rw [show adamX α β θ ε x₁ g (n + 1) - x₁ =
        (adamX α β θ ε x₁ g n - x₁) + adamDelta α β θ ε g n by
      rw [← adamX_succ_sub_eq_adamDelta α β θ ε x₁ g hn]; abel]
    have htri := norm_add_le (adamX α β θ ε x₁ g n - x₁) (adamDelta α β θ ε g n)
    have hdel : ‖adamDelta α β θ ε g n‖ ≤ D := norm_adamDelta_le_const hR hC hε g n
    push_cast; linarith

/-- Uniform deterministic bound on `‖∇f(x_t)‖` independent of `g`, for `t ≥ 1`. -/
theorem norm_gradient_adamX_le_const {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε L : ℝ} {a : ℕ → ℝ}
    {N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (hf : Optimization.IsLipschitzGrad L f)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    ‖gradient f (adamX α β θ ε x₁ g t)‖ ≤
      ‖gradient f x₁‖ + L * ((t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
        Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))))) := by
  have htri : ‖gradient f (adamX α β θ ε x₁ g t)‖ ≤
      ‖gradient f x₁‖ + ‖gradient f (adamX α β θ ε x₁ g t) - gradient f x₁‖ := by
    simpa [add_sub_cancel] using
      norm_add_le (gradient f x₁) (gradient f (adamX α β θ ε x₁ g t) - gradient f x₁)
  linarith [hf.norm_gradient_sub_le (adamX α β θ ε x₁ g t) x₁,
    mul_le_mul_of_nonneg_left (norm_adamX_sub_le_const hR hC hε x₁ g ht) hf.nonneg]

/-- Uniform deterministic bound on `|f(x_t)|` independent of `g`, for `t ≥ 1`. -/
theorem abs_f_adamX_le_const {α β θ : ℕ → ℝ} {βMax θLim C₀ θ' ε L : ℝ} {a : ℕ → ℝ}
    {N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N) (hε : 0 < ε)
    (hf : Optimization.IsLipschitzGrad L f)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    let R := (t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
      Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))))
    |f (adamX α β θ ε x₁ g t)| ≤
      |f x₁| + ‖gradient f x₁‖ * R + (3 * L / 2) * R ^ 2 := by
  intro R; set y := adamX α β θ ε x₁ g t
  have hR_nn : 0 ≤ R := mul_nonneg (Nat.cast_nonneg t) <| mul_nonneg (Real.sqrt_nonneg _) <|
    div_nonneg (mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le) (Real.sqrt_nonneg _)
  have hy_le : ‖y - x₁‖ ≤ R := norm_adamX_sub_le_const hR hC hε x₁ g ht
  have hL : 0 ≤ L := hf.nonneg
  have h2 : ‖y - x₁‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
  have hupper : f y - f x₁ ≤ ‖gradient f x₁‖ * R + (3 * L / 2) * R ^ 2 := by
    nlinarith [hf.apply_le_quadratic_upper x₁ y, real_inner_le_norm (gradient f x₁) (y - x₁),
      mul_le_mul_of_nonneg_left hy_le (norm_nonneg (gradient f x₁))]
  have hlower : f x₁ - f y ≤ ‖gradient f x₁‖ * R + (3 * L / 2) * R ^ 2 := by
    have hq := hf.apply_le_quadratic_upper y x₁
    have hin : inner ℝ (gradient f y) (x₁ - y) ≤ ‖gradient f y‖ * ‖y - x₁‖ := by
      rw [← norm_sub_rev x₁ y]; exact real_inner_le_norm _ _
    have h1 := mul_le_mul (norm_gradient_adamX_le_const hR hC hε hf x₁ g ht) hy_le (norm_nonneg _)
      (by positivity)
    rw [norm_sub_rev x₁ y] at hq; nlinarith
  have habs_sub := abs_le.mpr ⟨by linarith, hupper⟩
  have htri : |f y| ≤ |f x₁| + |f y - f x₁| := by
    simpa [add_sub_cancel] using abs_add_le (f x₁) (f y - f x₁)
  linarith

section Integrability

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax θLim C₀ θ' : ℝ}
variable {α β θ a : ℕ → ℝ} {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private theorem stronglyMeasurable_toLp_aux {m : MeasurableSpace Ω}
    (u : Fin d → Ω → ℝ) (hu : ∀ k, StronglyMeasurable[m] (u k)) :
    StronglyMeasurable[m] (fun ω => WithLp.toLp 2 (fun k => u k ω)) := by
  rw [show (fun ω => WithLp.toLp 2 (fun k => u k ω)) =
      fun ω => ∑ k : Fin d, u k ω • EuclideanSpace.single k (1 : ℝ) by
    funext ω; ext j; simp [Pi.single_apply]]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ =>
    (hu k).smul stronglyMeasurable_const

private theorem stronglyMeasurable_coord_aux {m : MeasurableSpace Ω}
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u) (k : Fin d) :
    StronglyMeasurable[m] (fun ω => u ω k) :=
  (EuclideanSpace.proj k).continuous.comp_stronglyMeasurable hu

theorem stronglyMeasurable_normalizedGradSeq
    (hg : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[ℱ t] (normalizedGradSeq θ ε g t) := by
  rw [show normalizedGradSeq θ ε g t = fun ω => WithLp.toLp 2 fun k =>
      Real.sqrt (1 - θ t) * g t ω k / Real.sqrt (vSeq θ ε g t ω k) by
    funext ω; ext k; exact normalizedGradSeq_apply θ ε g t ω k]
  refine stronglyMeasurable_toLp_aux _ fun k =>
    (stronglyMeasurable_const.mul (stronglyMeasurable_coord_aux (hg t ht) k)).div
      (Real.continuous_sqrt.comp_stronglyMeasurable
        (stronglyMeasurable_coord_aux (stronglyMeasurable_vSeq (θ := θ) (ε := ε) hg t) k))

theorem stronglyMeasurable_deltaCoordSeq (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    StronglyMeasurable[ℱ (t - 1)] (deltaCoordSeq ℱ μ g t) := by
  rw [show deltaCoordSeq ℱ μ g t = fun ω => WithLp.toLp 2 fun k =>
      Real.sqrt (deltaSqSeq ℱ μ g t ω k) by
    funext ω; ext k; exact deltaCoordSeq_apply ℱ μ g t ω k]
  exact stronglyMeasurable_toLp_aux _ fun k => Real.continuous_sqrt.comp_stronglyMeasurable
    (stronglyMeasurable_coord_aux (stronglyMeasurable_deltaSqSeq ℱ μ g t) k)

theorem integrable_deltaSeq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (t : ℕ) :
    Integrable (deltaSeq α β θ ε g t) μ :=
  Integrable.of_bound
    ((stronglyMeasurable_deltaSeq hA.g_meas t).mono (ℱ.le t)).aestronglyMeasurable
    (Real.sqrt d * (C₀ * chiSeq α θ 1 / Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))))
    (Filter.Eventually.of_forall fun ω => by
      rw [deltaSeq_def]; exact norm_adamDelta_le_const hR hC hA.eps_pos (fun s => g s ω) t)

theorem integrable_norm_deltaSeq_sq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (t : ℕ) :
    Integrable (fun ω => ‖deltaSeq α β θ ε g t ω‖ ^ 2) μ :=
  Integrable.of_bound
    (((stronglyMeasurable_deltaSeq hA.g_meas t).mono (ℱ.le t)).norm.pow 2).aestronglyMeasurable
    ((Real.sqrt d * (C₀ * chiSeq α θ 1 /
      Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))) ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), deltaSeq_def]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_adamDelta_le_const hR hC hA.eps_pos (fun s => g s ω) t) 2)

theorem integrable_f_xSeq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => f (xSeq α β θ ε x₁ g t ω)) μ :=
  let R := (t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
    Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))))
  Integrable.of_bound
    (hA.lipschitz_grad.differentiable.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_xSeq hA.g_meas t).mono (ℱ.le (t - 1)))).aestronglyMeasurable
    (|f x₁| + ‖gradient f x₁‖ * R + (3 * L / 2) * R ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, xSeq_def]
      exact abs_f_adamX_le_const hR hC hA.eps_pos hA.lipschitz_grad x₁ (fun s => g s ω) ht)

theorem integrable_grad_xSeq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => gradient f (xSeq α β θ ε x₁ g t ω)) μ :=
  Integrable.of_bound
    (hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      ((stronglyMeasurable_xSeq hA.g_meas t).mono (ℱ.le (t - 1)))).aestronglyMeasurable
    (‖gradient f x₁‖ + L * ((t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
      Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ'))))))
    (Filter.Eventually.of_forall fun ω => by
      rw [xSeq_def]
      exact norm_gradient_adamX_le_const hR hC hA.eps_pos hA.lipschitz_grad x₁ (fun s => g s ω) ht)

theorem integrable_norm_grad_xSeq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => ‖gradient f (xSeq α β θ ε x₁ g t ω)‖) μ :=
  (integrable_grad_xSeq hR hC hA ht).norm

theorem integrable_inner_grad_delta [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω =>
      inner ℝ (gradient f (xSeq α β θ ε x₁ g t ω)) (deltaSeq α β θ ε g t ω)) μ := by
  set D := Real.sqrt d * (C₀ * chiSeq α θ 1 /
    Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))
  have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg hR.C₀_pos.le (hR.chi_pos le_rfl).le) (Real.sqrt_nonneg _))
  have hmg : StronglyMeasurable[m₀] (fun ω => gradient f (xSeq α β θ ε x₁ g t ω)) :=
    hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      ((stronglyMeasurable_xSeq hA.g_meas t).mono (ℱ.le (t - 1)))
  have hmd : StronglyMeasurable[m₀] (deltaSeq α β θ ε g t) :=
    (stronglyMeasurable_deltaSeq hA.g_meas t).mono (ℱ.le t)
  refine Integrable.of_bound
    (continuous_inner.comp_stronglyMeasurable (hmg.prodMk hmd)).aestronglyMeasurable
    ((‖gradient f x₁‖ + L * ((t : ℝ) * D)) * D) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, xSeq_def, deltaSeq_def]
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul
        (norm_gradient_adamX_le_const hR hC hA.eps_pos hA.lipschitz_grad x₁ (fun s => g s ω) ht)
        (norm_adamDelta_le_const hR hC hA.eps_pos (fun s => g s ω) t) (norm_nonneg _)
        (add_nonneg (norm_nonneg _)
          (mul_nonneg hA.lipschitz_grad.nonneg (mul_nonneg (Nat.cast_nonneg t) hD_nn)))))

theorem integrable_weightedNormSq_grad_etaHat [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω =>
      weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω) (gradient f (xSeq α β θ ε x₁ g t ω))) μ := by
  simp_rw [weightedNormSq_def]
  refine integrable_finsetSum Finset.univ fun k _ => ?_
  set Gmax := ‖gradient f x₁‖ + L * ((t : ℝ) * (Real.sqrt d * (C₀ * chiSeq α θ 1 /
    Real.sqrt (constC1 θ θ' N * (1 - gammaVal βMax θ')))))
  set Emax := α t / Real.sqrt (thetaProd θ t 0 * ε)
  have hme := stronglyMeasurable_coord_aux
    ((stronglyMeasurable_etaHatSeq ℱ μ (α := α) (θ := θ) (ε := ε) hA.g_meas t).mono
      (ℱ.le (t - 1))) k
  have hmg : StronglyMeasurable[m₀] (fun ω => gradient f (xSeq α β θ ε x₁ g t ω) k) :=
    stronglyMeasurable_coord_aux (hA.lipschitz_grad.continuous_gradient.comp_stronglyMeasurable
      ((stronglyMeasurable_xSeq hA.g_meas t).mono (ℱ.le (t - 1)))) k
  refine Integrable.of_bound (hme.mul (hmg.pow 2)).aestronglyMeasurable (Emax * Gmax ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      have he_nn : 0 ≤ etaHatSeq ℱ μ α θ ε g t ω k := by
        rw [etaHatSeq_apply]; exact div_nonneg (hR.alpha_pos t ht).le (Real.sqrt_nonneg _)
      have he_le : etaHatSeq ℱ μ α θ ε g t ω k ≤ Emax := by
        rw [etaHatSeq_apply]
        exact div_le_div_of_nonneg_left (hR.alpha_pos t ht).le
          (Real.sqrt_pos.mpr (mul_pos (thetaProd_pos hR.theta_pos t 0) hA.eps_pos))
          (Real.sqrt_le_sqrt
            (vHatSeq_ge_thetaProd_mul_eps ℱ μ hR.theta_pos hR.theta_lt_one g ht ω k))
      have hgk_le : |gradient f (xSeq α β θ ε x₁ g t ω) k| ≤ Gmax := by
        rw [← Real.norm_eq_abs, xSeq_def]
        exact le_trans (PiLp.norm_apply_le _ k)
          (norm_gradient_adamX_le_const hR hC hA.eps_pos hA.lipschitz_grad x₁ (fun s => g s ω) ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he_nn (sq_nonneg _))]
      exact mul_le_mul he_le (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgk_le 2)
        (sq_nonneg _) (div_nonneg (hR.alpha_pos t ht).le (Real.sqrt_nonneg _)))

theorem integrable_norm_normalizedGradSeq_sq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => ‖normalizedGradSeq θ ε g t ω‖ ^ 2) μ :=
  Integrable.of_bound
    (((stronglyMeasurable_normalizedGradSeq hA.g_meas ht).mono (ℱ.le t)).norm.pow
      2).aestronglyMeasurable
    (d : ℝ) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        show normalizedGradSeq θ ε g t ω = normalizedGrad θ ε (fun s => g s ω) t by
          ext k; rw [normalizedGradSeq_apply, normalizedGrad_apply, vSeq_def]]
      exact norm_normalizedGrad_sq_le_dim hR.theta_pos hR.theta_lt_one hA.eps_pos
        (fun s => g s ω) ht)

theorem integrable_g_coord_sq
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    Integrable (fun ω => (g t ω k) ^ 2) μ :=
  (hA.g_sq_integrable t ht).mono'
    (((stronglyMeasurable_coord_aux (hA.g_meas t ht) k).mono (ℱ.le t)).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (g t ω) k) 2)

theorem integrable_g_coord [IsProbabilityMeasure μ]
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    Integrable (fun ω => g t ω k) μ :=
  ((integrable_const (1 : ℝ)).add (integrable_g_coord_sq hA ht k)).mono'
    ((stronglyMeasurable_coord_aux (hA.g_meas t ht) k).mono (ℱ.le t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|g t ω k| - 1), sq_abs (g t ω k)])

theorem integrable_g [IsProbabilityMeasure μ]
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (g t) μ :=
  ((integrable_const (1 : ℝ)).add (hA.g_sq_integrable t ht)).mono'
    ((hA.g_meas t ht).mono (ℱ.le t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Pi.add_apply]; nlinarith [sq_nonneg (‖g t ω‖ - 1)])

theorem integrable_vSeq_coord [IsProbabilityMeasure μ]
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (t : ℕ) (k : Fin d) :
    Integrable (fun ω => vSeq θ ε g t ω k) μ := by
  induction t with
  | zero => simpa only [vSeq_zero] using integrable_const ε
  | succ n ih =>
    simp_rw [vSeq_succ]
    exact (ih.const_mul _).add ((integrable_g_coord_sq hA (Nat.succ_pos n) k).const_mul _)

theorem integrable_deltaSqSeq_coord
    (ℱ : Filtration ℕ m₀) (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    Integrable (fun ω => deltaSqSeq ℱ μ g t ω k) μ := by
  simp_rw [deltaSqSeq_apply]
  exact (integrable_const (0 : ℝ)).sup MeasureTheory.integrable_condExp

theorem integrable_vHatSeq_coord [IsProbabilityMeasure μ]
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) (t : ℕ) (k : Fin d) :
    Integrable (fun ω => vHatSeq ℱ μ θ ε g t ω k) μ := by
  simp_rw [vHatSeq_apply]
  exact ((integrable_vSeq_coord hA (t - 1) k).const_mul _).add
    ((integrable_deltaSqSeq_coord ℱ μ g t k).const_mul _)

theorem integrable_l1Norm_vHatSeq [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => l1Norm (vHatSeq ℱ μ θ ε g t ω)) μ := by
  have hEq : (fun ω => l1Norm (vHatSeq ℱ μ θ ε g t ω)) =
      fun ω => ∑ k : Fin d, vHatSeq ℱ μ θ ε g t ω k := by
    funext ω; rw [l1Norm_def]
    exact Finset.sum_congr rfl fun k _ =>
      abs_of_pos (vHatSeq_pos ℱ μ hR.theta_pos hR.theta_lt_one hA.eps_pos g ht ω k)
  rw [hEq]
  exact integrable_finsetSum Finset.univ fun k _ => integrable_vHatSeq_coord hA t k

end Integrability

end

end

end Papers.arxiv_2101_05471
