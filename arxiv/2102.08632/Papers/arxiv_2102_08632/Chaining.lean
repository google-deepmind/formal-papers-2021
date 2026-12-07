module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.RandomSampling

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Chaining Tail Bound for Random Sampling

Dyadic chaining bound over the `ε`-nets of `unitConcentratedSet` (`V(R, S, δ)`), combining
covering-number bounds, sample moment/supremum bounds, and Bernstein's inequality
(`Random.tex`, Section 4, Lemma 4.4).

## Main declarations

* `Papers.«arxiv-2102.08632».lemma4_3_chaining`: exponential tail bound on
  `P {ω | ∃ f ∈ V(R, S₀, δ), lambda ≤ |∑ j, ∑ i, Z_{i, j}(f) ω|}` with constants `G, C₂ > 0`
  independent of `R, S₀, l, m, lambda`, for all `0 < R, 0 < S₀` (`Random.tex:403-505` states the
  proof with `R, S ≥ 1` at line `499`, which here is generalized to all positive `R, S₀`).

## Source correspondence

* Section 4 (`Random.tex:403-505`): Lemma 4.4.
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)

section Chaining

private lemma rpow_two_div_pow_four_ge {n : ℕ} {r : ℕ} (hr : 1 ≤ r) :
    Real.exp 4 / 1024 * (Real.log 2 / (n + 3 : ℝ)) ^ 4 ≤
      (2 : ℝ) ^ ((r : ℝ) / (n + 3 : ℝ)) / (4 * (r : ℝ) ^ 4) := by
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hn3_pos : (0 : ℝ) < n + 3 := by positivity
  set t : ℝ := Real.log 2 * (r : ℝ) / (4 * ((n : ℝ) + 3))
  have ht_pos : 0 < t := by positivity
  have hratio : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have hexp_ge : Real.exp 4 * t ^ 4 ≤ (2 : ℝ) ^ ((r : ℝ) / (n + 3 : ℝ)) := by
    have h4 : t ^ 4 ≤ Real.exp (4 * (t - 1)) := by
      calc t ^ 4 ≤ (Real.exp (t - 1)) ^ 4 := pow_le_pow_left₀ ht_pos.le hratio 4
        _ = Real.exp (4 * (t - 1)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc Real.exp 4 * t ^ 4 ≤ Real.exp 4 * Real.exp (4 * (t - 1)) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = Real.exp (Real.log 2 * ((r : ℝ) / (n + 3 : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [t]
          field_simp
          ring
      _ = (2 : ℝ) ^ ((r : ℝ) / (n + 3 : ℝ)) := (Real.rpow_def_of_pos two_pos _).symm
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp 4 * (Real.log 2 / (n + 3 : ℝ)) ^ 4 * (4 * (r : ℝ) ^ 4)
      = 1024 * (Real.exp 4 * t ^ 4) := by
        dsimp only [t]
        field_simp
        ring
    _ ≤ 1024 * (2 : ℝ) ^ ((r : ℝ) / (n + 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_ge (by norm_num)
    _ = (2 : ℝ) ^ ((r : ℝ) / (n + 3 : ℝ)) * 1024 := by ring

private lemma log_div_pow_le {x : ℝ} (hx : 1 ≤ x) {p : ℝ} (hp : 0 < p) :
    Real.log x / x ^ p ≤ 1 / p := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
  have hlog : Real.log (x ^ p) ≤ x ^ p - 1 := Real.log_le_sub_one_of_pos hxp_pos
  rw [Real.log_rpow hx_pos] at hlog
  have h1 : p * Real.log x ≤ x ^ p := by linarith
  rw [div_le_div_iff₀ hxp_pos hp]
  linarith

private lemma tsum_exp_neg_rpow_le {u v : ℝ} (hu : 1 < u) (hv : 0 < v) :
    Summable (fun r : ℕ ↦ Real.exp (-(u ^ (r + 2) * v))) ∧
      ∑' r : ℕ, Real.exp (-(u ^ (r + 2) * v)) ≤
        (1 / (u * v * Real.log u)) * Real.exp (-(u * v)) := by
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu
  set q : ℝ := Real.exp (-(u * v * Real.log u))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < u * v * Real.log u := by positivity
    linarith)
  have hgeom : Summable (fun r : ℕ ↦ Real.exp (-(u * v)) * q ^ (r + 1)) :=
    ((summable_geometric_of_lt_one hq_nn hq_lt1).comp_injective Nat.succ_injective).mul_left _
  have hterm (r : ℕ) :
      Real.exp (-(u ^ (r + 2) * v)) ≤ Real.exp (-(u * v)) * q ^ (r + 1) := by
    have hpow : 1 + ((r + 1 : ℕ) : ℝ) * Real.log u ≤ u ^ (r + 1) := by
      have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : 1 + ((r + 1 : ℕ) : ℝ) * (u - 1) ≤ u ^ (r + 1) := by
        simpa [add_sub_cancel] using one_add_mul_le_pow (a := u - 1) (by linarith) (r + 1)
      have h3 : ((r + 1 : ℕ) : ℝ) * Real.log u ≤ ((r + 1 : ℕ) : ℝ) * (u - 1) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith
    have hexp_le : u * v * (1 + ((r + 1 : ℕ) : ℝ) * Real.log u) ≤ u ^ (r + 2) * v := by
      calc u * v * (1 + ((r + 1 : ℕ) : ℝ) * Real.log u)
          ≤ u * v * u ^ (r + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = u ^ (r + 2) * v := by rw [pow_succ']; ring
    rw [show q ^ (r + 1) = Real.exp (-(((r + 1 : ℕ) : ℝ) * (u * v * Real.log u))) by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hsumm : Summable (fun r : ℕ ↦ Real.exp (-(u ^ (r + 2) * v))) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm hgeom
  refine ⟨hsumm, ?_⟩
  have hsum_le : ∑' r : ℕ, Real.exp (-(u ^ (r + 2) * v)) ≤
      ∑' r : ℕ, Real.exp (-(u * v)) * q ^ (r + 1) :=
    hsumm.tsum_le_tsum hterm hgeom
  have hgeom_eq : ∑' r : ℕ, Real.exp (-(u * v)) * q ^ (r + 1) =
      Real.exp (-(u * v)) * (q / (1 - q)) := by
    rw [tsum_mul_left, show (fun r : ℕ ↦ q ^ (r + 1)) = fun r ↦ q * q ^ r from
      funext fun r ↦ pow_succ' q r, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1,
      div_eq_mul_inv]
  have hq_bd : q / (1 - q) ≤ 1 / (u * v * Real.log u) := by
    set t : ℝ := u * v * Real.log u
    have ht : 0 < t := by positivity
    have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hq_inv : q = (Real.exp t)⁻¹ := by dsimp only [q, t]; rw [Real.exp_neg]
    have h1q : 0 < 1 - q := sub_pos.2 hq_lt1
    have hsub : t * q ≤ 1 - q := by
      rw [hq_inv, mul_inv_le_iff₀ (Real.exp_pos t), sub_mul, one_mul,
        inv_mul_cancel₀ (Real.exp_pos t).ne']
      linarith
    rw [div_le_div_iff₀ h1q ht, one_mul]
    linarith
  refine hsum_le.trans (hgeom_eq.le.trans ?_)
  rw [mul_comm (1 / (u * v * Real.log u))]
  exact mul_le_mul_of_nonneg_left hq_bd (Real.exp_pos _).le

private lemma zeta_two_tail_sum_lt :
    (∑' r : ℕ, (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2) < 0.7 := by
  have hz := hasSum_zeta_two
  have hsplit : HasSum (fun r : ℕ ↦ (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 - (1 / (0 : ℝ) ^ 2 + 1 / (1 : ℝ) ^ 2)) := by
    simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).2 hz
  have htsum : ∑' r : ℕ, (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 - 1 := by
    rw [hsplit.tsum_eq]
    norm_num
  rw [htsum]
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  nlinarith

private lemma chaining_cov_exp_le {n : ℕ} {C₀ C₁ M_lin D D_max R S₀ C₃ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hD_le : D ≤ D_max) (hDmax_ge1 : 1 ≤ D_max)
    (hlog8_le : Real.log (8 * D_max) ≤ 3 + Real.log D_max)
    (hM_lin : M_lin = 4 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + 2 * Real.log D_max + 2)
    (hC₃ : C₃ = C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin)
    (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) {r m : ℕ} (hm : m ≤ r + 1) :
    C₀ * ((R + S₀ + 2) ^ (n + 1) + C₁ * ((1 / 2 : ℝ) ^ (m + 1)) ^
      (-((n + 1 : ℝ) / (n + 2 : ℝ)))) *
        Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (((n : ℝ) + 2) / ((n : ℝ) + 3))) ^ (r + 2) * C₃ := by
  set u : ℝ := (2 : ℝ) ^ (((n : ℝ) + 2) / ((n : ℝ) + 3))
  have hlogD_nn : 0 ≤ Real.log D_max := Real.log_nonneg hDmax_ge1
  have hM_lin_nn : 0 ≤ M_lin := by
    rw [hM_lin]; positivity
  have hu_eq : u ^ (r + 2) = (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) := by
    dsimp only [u]
    rw [← Real.rpow_natCast _ (r + 2), ← Real.rpow_mul two_pos.le]
    congr 1; ring
  have hcard_log_le : Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) ≤
      ((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (8 * D_max) := by
    have h8D : 8 * D / (1 / 2 : ℝ) ^ (m + 1) ≤ 8 * D_max * 2 ^ (m + 1) := by
      rw [div_eq_mul_inv, one_div, inv_pow, inv_inv]
      gcongr
    have h8D_ge1 : 1 ≤ 8 * D_max * 2 ^ (m + 1) := by
      have h2pow : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ one_le_two
      nlinarith only [hDmax_ge1, h2pow]
    have hmax : max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)) ≤ 8 * D_max * 2 ^ (m + 1) :=
      max_le h8D_ge1 h8D
    calc Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))
        ≤ Real.log (8 * D_max * 2 ^ (m + 1)) := Real.log_le_log (by positivity) hmax
      _ = Real.log (8 * D_max) + Real.log ((2 : ℝ) ^ (m + 1)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (8 * D_max) := by
          rw [Real.log_pow]; ring
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by norm_cast; omega
  have hn23 : (0 : ℝ) < (n + 2 : ℝ) / (n + 3 : ℝ) := by positivity
  have hpow_m : ((1 / 2 : ℝ) ^ (m + 1)) ^ (-((n + 1 : ℝ) / (n + 2 : ℝ))) =
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) := by
    rw [one_div, inv_pow, Real.inv_rpow (pow_nonneg zero_le_two _),
      Real.rpow_neg (pow_nonneg zero_le_two _), inv_inv,
      ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul zero_le_two]
  have hfrac_id : (n + 1 : ℝ) / (n + 2 : ℝ) + 1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))) =
      (n + 2 : ℝ) / (n + 3 : ℝ) := by field_simp; ring
  have hx_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) :=
    Real.one_le_rpow one_le_two (Nat.cast_nonneg _)
  have hlog_div1 : Real.log ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) /
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) ≤
      1 / ((n + 2 : ℝ) / (n + 3 : ℝ)) := by
    have h := log_div_pow_le hx_ge1 hn23
    rw [← Real.rpow_mul zero_le_two] at h
    exact h
  have hlog_div2 : Real.log ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) /
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) ≤
      1 / (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ)))) := by
    have h := log_div_pow_le hx_ge1 (by positivity : 0 < 1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))
    rw [← Real.rpow_mul zero_le_two] at h
    exact h
  have hm_log_le1 : ((m + 1 : ℕ) : ℝ) * Real.log 2 /
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) ≤
      (n + 3 : ℝ) / (n + 2 : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.rpow_natCast, Real.log_pow]
    rw [← h1]
    exact hlog_div1.trans_eq (by field_simp)
  have hm_log_le2 : ((m + 1 : ℕ) : ℝ) * Real.log 2 /
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) ≤
      ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
    have h1 : Real.log ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.rpow_natCast, Real.log_pow]
    rw [← h1]
    exact hlog_div2.trans_eq (by field_simp)
  have hu_ge_m : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) ≤ u ^ (r + 2) := by
    rw [hu_eq]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hm1_le hn23.le)
  have hm_inv_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hm_gap_ge1 : (1 : ℝ) ≤
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hterm1 : (R + S₀ + 2) ^ (n + 1) * Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) ≤
      u ^ (r + 2) * ((R + S₀ + 2) ^ (n + 1) * (M_lin / 2)) := by
    have hlog_div_le : Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) /
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) ≤ M_lin / 2 := by
      calc Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) /
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ)))
          ≤ (((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (8 * D_max)) /
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) :=
            div_le_div_of_nonneg_right hcard_log_le (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 /
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) +
            Real.log (8 * D_max) /
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) := add_div _ _ _
        _ ≤ (n + 3 : ℝ) / (n + 2 : ℝ) + (3 + Real.log D_max) := by
            refine add_le_add hm_log_le1 ?_
            refine (div_le_self (Real.log_nonneg (by nlinarith only [hDmax_ge1])) hm_inv_ge1).trans
              hlog8_le
        _ ≤ M_lin / 2 := by
            have hrat : (n + 3 : ℝ) / (n + 2 : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by positivity)]
              linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            rw [hM_lin]; nlinarith only [hrat, hn0, hlogD_nn]
    have hlog_le' : Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) ≤
        u ^ (r + 2) * (M_lin / 2) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) <
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))))).1 hlog_div_le
      calc Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))
          ≤ (M_lin / 2) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) := h1
        _ ≤ (M_lin / 2) * u ^ (r + 2) := by gcongr
        _ = u ^ (r + 2) * (M_lin / 2) := by ring
    calc (R + S₀ + 2) ^ (n + 1) * Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))
        ≤ (R + S₀ + 2) ^ (n + 1) * (u ^ (r + 2) * (M_lin / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le' (by positivity)
      _ = u ^ (r + 2) * ((R + S₀ + 2) ^ (n + 1) * (M_lin / 2)) := by ring
  have hterm2 :
      C₁ * ((1 / 2 : ℝ) ^ (m + 1)) ^ (-((n + 1 : ℝ) / (n + 2 : ℝ))) *
        Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) ≤
      u ^ (r + 2) * (C₁ * M_lin) := by
    rw [hpow_m]
    have hprod_pow :
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) =
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) := by
      rw [← Real.rpow_add two_pos, ← mul_add, hfrac_id]
    have hlog_div_le2 : Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) /
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) ≤
        M_lin := by
      calc Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) /
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ)))))
          ≤ (((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (8 * D_max)) /
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) :=
            div_le_div_of_nonneg_right hcard_log_le (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 /
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) +
            Real.log (8 * D_max) /
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))) := add_div _ _ _
        _ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 3) + (3 + Real.log D_max) := by
            refine add_le_add hm_log_le2 ?_
            refine (div_le_self (Real.log_nonneg (by nlinarith only [hDmax_ge1])) hm_gap_ge1).trans
              hlog8_le
        _ ≤ M_lin := by
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            rw [hM_lin]; nlinarith only [hn0, hlogD_nn]
    have hmul_le2 :
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
          Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) ≤
        u ^ (r + 2) * M_lin := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) <
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ))))))).1 hlog_div_le2
      calc (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
            Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))
          ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
              (M_lin * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) *
                (1 / (((n + 2 : ℝ)) * ((n + 3 : ℝ)))))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) * M_lin := by
            rw [← mul_assoc, mul_comm _ M_lin, mul_assoc, hprod_pow, mul_comm]
        _ ≤ u ^ (r + 2) * M_lin := by gcongr
    calc C₁ * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
          Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))
        = C₁ * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
            Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))) := by ring
      _ ≤ C₁ * (u ^ (r + 2) * M_lin) := mul_le_mul_of_nonneg_left hmul_le2 hC₁.le
      _ = u ^ (r + 2) * (C₁ * M_lin) := by ring
  calc C₀ * ((R + S₀ + 2) ^ (n + 1) + C₁ * ((1 / 2 : ℝ) ^ (m + 1)) ^
        (-((n + 1 : ℝ) / (n + 2 : ℝ)))) *
          Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))
      = C₀ * ((R + S₀ + 2) ^ (n + 1) * Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1))) +
          C₁ * ((1 / 2 : ℝ) ^ (m + 1)) ^ (-((n + 1 : ℝ) / (n + 2 : ℝ))) *
            Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (m + 1)))) := by ring
    _ ≤ C₀ * (u ^ (r + 2) * ((R + S₀ + 2) ^ (n + 1) * (M_lin / 2)) +
          u ^ (r + 2) * (C₁ * M_lin)) := by gcongr
    _ = (1 / 2 : ℝ) * u ^ (r + 2) * C₃ := by rw [hC₃]; ring

private lemma chaining_bern_exp_ge (n r : ℕ) :
    ((2 : ℝ) ^ (((n : ℝ) + 2) / ((n : ℝ) + 3))) ^ (r + 2) *
        (Real.exp 4 / (32 * 1024) * (Real.log 2 / ((n : ℝ) + 3)) ^ 4) ≤
      (2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4) := by
  set u : ℝ := (2 : ℝ) ^ (((n : ℝ) + 2) / ((n : ℝ) + 3))
  set C₂ : ℝ := Real.exp 4 / (32 * 1024) * (Real.log 2 / ((n : ℝ) + 3)) ^ 4
  have hu_eq : u ^ (r + 2) = (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ))) := by
    dsimp only [u]
    rw [← Real.rpow_natCast _ (r + 2), ← Real.rpow_mul two_pos.le]
    congr 1; ring
  have hsplit : (2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) =
      u ^ (r + 2) * (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) / 2 := by
    rw [hu_eq, ← Real.rpow_add two_pos,
      show ((r + 2 : ℕ) : ℝ) * ((n + 2 : ℝ) / (n + 3 : ℝ)) +
        ((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ) = ((r + 2 : ℕ) : ℝ) by field_simp; ring,
      show ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_one, mul_div_cancel_right₀ _ two_ne_zero]
  have hr_pow : ((r + 2 : ℕ) : ℝ) ^ 4 ≤ 16 * ((r + 1 : ℕ) : ℝ) ^ 4 := by
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hr2 : ((r + 2 : ℕ) : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((r + 2 : ℕ) : ℝ) ^ 4 ≤ (2 * ((r + 1 : ℕ) : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hr2 4
      _ = 16 * ((r + 1 : ℕ) : ℝ) ^ 4 := by ring
  have hmin := rpow_two_div_pow_four_ge (n := n) (r := r + 1) (by omega)
  have hstep1 :
      (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / (n + 3 : ℝ)) ≤
        (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity))
  have hstep2 :
      Real.exp 4 / 1024 * (Real.log 2 / (n + 3 : ℝ)) ^ 4 ≤
        (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) / (4 * ((r + 1 : ℕ) : ℝ) ^ 4) :=
    hmin.trans (div_le_div_of_nonneg_right hstep1 (by positivity))
  have hstep3 :
      C₂ ≤ (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) /
        (2 * (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) := by
    calc C₂ = (Real.exp 4 / 1024 * (Real.log 2 / (n + 3 : ℝ)) ^ 4) / 32 := by
            dsimp only [C₂]; ring
      _ ≤ ((2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) /
            (4 * ((r + 1 : ℕ) : ℝ) ^ 4)) / 32 :=
          div_le_div_of_nonneg_right hstep2 (by norm_num)
      _ = (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) /
            (2 * (4 * (16 * ((r + 1 : ℕ) : ℝ) ^ 4))) := by ring
      _ ≤ (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) /
            (2 * (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) := by gcongr
  rw [hsplit, div_div]
  calc u ^ (r + 2) * C₂
      ≤ u ^ (r + 2) * ((2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) /
          (2 * (4 * ((r + 2 : ℕ) : ℝ) ^ 4))) :=
        mul_le_mul_of_nonneg_left hstep3 (pow_nonneg (by positivity) _)
    _ = u ^ (r + 2) * (2 : ℝ) ^ (((r + 2 : ℕ) : ℝ) / (n + 3 : ℝ)) /
          (2 * (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) := by ring

private lemma chaining_nullCube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ} {R S₀ : ℝ} {W : Fin l × Fin m → Ω → Pt n}
    (hW_unif : ∀ idx, pdf.IsUniform (W idx) (cube n R S₀) P (measR n)) :
    P (⋃ idx : Fin l × Fin m, W idx ⁻¹' (cube n R S₀)ᶜ) = 0 := by
  refine measure_iUnion_null fun idx ↦ ?_
  rw [(hW_unif idx).measure_preimage (measurableSet_cube n R S₀).compl,
    Set.inter_compl_self, measure_empty, ENNReal.zero_div]

private lemma chaining_cov_inclusion {Ω : Type*} {n l m : ℕ}
    {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞} {c α β R S₀ δ lambda : ℝ}
    (hn : 0 < n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hR : 0 < R) (hS₀ : 0 < S₀) (hlam_pos : 0 < lambda) (W : Fin l × Fin m → Ω → Pt n)
    (net : ℕ → Finset (Pt n → ℝ))
    (hnet_sub : ∀ r, (net r : Set (Pt n → ℝ)) ⊆ unitConcentratedSet n K p q R S₀ δ)
    (hnet_cov : ∀ r, ∀ f ∈ unitConcentratedSet n K p q R S₀ δ,
      ∃ g ∈ net r, (∀ z ∈ cube n R S₀, |f z - g z| ≤ (1 / 2 : ℝ) ^ (r + 1)) ∧
        mixedCubeNorm n R S₀ (f - g) ∞ ∞ ≤ (1 / 2 : ℝ) ^ (r + 1))
    (pairSet : ℕ → Finset ((Pt n → ℝ) × (Pt n → ℝ)))
    (hpair_def : ∀ r, pairSet r = (net (r + 1) ×ˢ net r).filter fun pr ↦
      mixedCubeNorm n R S₀ (pr.1 - pr.2) ∞ ∞ ≤ 3 * (1 / 2 : ℝ) ^ (r + 2)) :
    {ω | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
        lambda ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω|} \
      (⋃ idx : Fin l × Fin m, W idx ⁻¹' (cube n R S₀)ᶜ) ⊆
      (⋃ g ∈ net 0,
        {ω | lambda / 2 ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) g ω|}) ∪
      ⋃ r : ℕ, ⋃ pr ∈ pairSet r,
        {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
          |∑ j : Fin m, ∑ i : Fin l,
            (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
              centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|} := by
  rintro ω ⟨hω, hω_nc⟩
  have hW_cube : ∀ idx : Fin l × Fin m, W idx ω ∈ cube n R S₀ := fun idx ↦ by
    by_contra hnot
    exact hω_nc (Set.mem_iUnion.2 ⟨idx, hnot⟩)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  obtain ⟨hE₁, hE₂⟩ := hnot
  obtain ⟨f, hf_mem, hflam⟩ := hω
  have hfV := ((mem_concentratedSet_iff n K p q R S₀ δ).1
    ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf_mem).1).1
  have hf_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg
    hIdem hfV
  choose fr hfr_mem hfr_dist using fun r : ℕ ↦ hnet_cov r f hf_mem
  have hfgV (u : Pt n → ℝ) (hu : u ∈ unitConcentratedSet n K p q R S₀ δ) : Continuous u :=
    continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem
      ((mem_concentratedSet_iff n K p q R S₀ δ).1
        ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hu).1).1
  have hr0_bd : |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω| <
      lambda / 2 := by
    by_contra! hge
    exact hE₁ (Set.mem_biUnion (hfr_mem 0) hge)
  have hpair_bd (r : ℕ) :
      |∑ j : Fin m, ∑ i : Fin l,
        (centeredSampleRV n R S₀ (W (i, j)) (fr (r + 1)) ω -
          centeredSampleRV n R S₀ (W (i, j)) (fr r) ω)| <
        lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) := by
    by_contra! hge
    have hmem_pair : (fr (r + 1), fr r) ∈ pairSet r := by
      rw [hpair_def r, Finset.mem_filter]
      refine ⟨Finset.mem_product.2 ⟨hfr_mem (r + 1), hfr_mem r⟩, ?_⟩
      have hdiff_cont : Continuous (fr (r + 1) - fr r) :=
        (hfgV _ (hnet_sub _ (hfr_mem (r + 1)))).sub (hfgV _ (hnet_sub _ (hfr_mem r)))
      have hpt (z : Pt n) (hz : z ∈ cube n R S₀) :
          |(fr (r + 1) - fr r) z| ≤ 3 * (1 / 2 : ℝ) ^ (r + 2) := by
        have h1 := (hfr_dist (r + 1)).1 z hz
        have h2 := (hfr_dist r).1 z hz
        have htri := abs_sub_le (fr (r + 1) z) (f z) (fr r z)
        rw [abs_sub_comm (fr (r + 1) z) (f z)] at htri
        have hsum_pow : (1 / 2 : ℝ) ^ (r + 1 + 1) + (1 / 2 : ℝ) ^ (r + 1) =
            3 * (1 / 2 : ℝ) ^ (r + 2) := by
          rw [show r + 1 + 1 = r + 2 by ring, pow_succ' (1 / 2 : ℝ) (r + 1)]
          ring
        change |fr (r + 1) z - fr r z| ≤ 3 * (1 / 2 : ℝ) ^ (r + 2)
        linarith only [h1, h2, htri, hsum_pow]
      exact eMixedCubeNorm_le_of_bound hdiff_cont.aestronglyMeasurable (by positivity) hpt
    exact hE₂ (Set.mem_iUnion.2 ⟨r, Set.mem_biUnion hmem_pair hge⟩)
  have htail_eps (N : ℕ) :
      |∑ j : Fin m, ∑ i : Fin l,
        (centeredSampleRV n R S₀ (W (i, j)) f ω -
          centeredSampleRV n R S₀ (W (i, j)) (fr N) ω)| ≤
        2 * (l * m : ℝ) * (1 / 2 : ℝ) ^ (N + 1) := by
    have hpt_idx (idx : Fin l × Fin m) :
        |centeredSampleRV n R S₀ (W idx) f ω -
          centeredSampleRV n R S₀ (W idx) (fr N) ω| ≤ 2 * (1 / 2 : ℝ) ^ (N + 1) := by
      have hg_cont := hfgV _ (hnet_sub N (hfr_mem N))
      have htri_bd : ∀ w ∈ cube n R S₀,
          |(|f w| - |fr N w|)| ≤ (1 / 2 : ℝ) ^ (N + 1) := fun w hw ↦
        (abs_abs_sub_abs_le_abs_sub (f w) (fr N w)).trans ((hfr_dist N).1 w hw)
      have hint_diff :
          |(R ^ n * S₀)⁻¹ * ((∫ z in cube n R S₀, |f z| ∂measR n) -
            ∫ z in cube n R S₀, |fr N z| ∂measR n)| ≤ (1 / 2 : ℝ) ^ (N + 1) := by
        have hf_int := hf_cont.abs.continuousOn.integrableOn_compact
          (μ := measR n) (isCompact_cube n R S₀)
        have hg_int := hg_cont.abs.continuousOn.integrableOn_compact
          (μ := measR n) (isCompact_cube n R S₀)
        rw [← integral_sub hf_int hg_int, abs_mul,
          abs_of_nonneg (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)]
        have h1 := abs_integral_le_integral_abs
          (f := fun z ↦ |f z| - |fr N z|) (μ := (measR n).restrict (cube n R S₀))
        have h2 : ∫ z in cube n R S₀, |(|f z| - |fr N z|)| ∂measR n ≤
            ∫ _ in cube n R S₀, (1 / 2 : ℝ) ^ (N + 1) ∂measR n := by
          refine setIntegral_mono_on (hf_int.sub hg_int).norm
            (integrableOn_const
              (hs := by rw [volume_cube hR.le]; exact ENNReal.ofReal_lt_top.ne))
            (measurableSet_cube n R S₀) htri_bd
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_cube hR.le,
          ENNReal.toReal_ofReal (mul_pos (pow_pos hR n) hS₀).le] at h2
        calc (R ^ n * S₀)⁻¹ * |∫ z in cube n R S₀, (|f z| - |fr N z|) ∂measR n|
            ≤ (R ^ n * S₀)⁻¹ * ((R ^ n * S₀) * (1 / 2 : ℝ) ^ (N + 1)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2)
                (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)
          _ = (1 / 2 : ℝ) ^ (N + 1) :=
              inv_mul_cancel_left₀ (mul_pos (pow_pos hR n) hS₀).ne' _
      have hrew : centeredSampleRV n R S₀ (W idx) f ω -
          centeredSampleRV n R S₀ (W idx) (fr N) ω =
          (|f (W idx ω)| - |fr N (W idx ω)|) -
          (R ^ n * S₀)⁻¹ * ((∫ z in cube n R S₀, |f z| ∂measR n) -
            ∫ z in cube n R S₀, |fr N z| ∂measR n) := by
        simp only [centeredSampleRV_def]; ring
      rw [hrew]
      exact (abs_sub _ _).trans
        ((add_le_add (htri_bd (W idx ω) (hW_cube idx)) hint_diff).trans_eq (two_mul _).symm)
    calc |∑ j : Fin m, ∑ i : Fin l,
          (centeredSampleRV n R S₀ (W (i, j)) f ω -
            centeredSampleRV n R S₀ (W (i, j)) (fr N) ω)|
        ≤ ∑ j : Fin m, |∑ i : Fin l,
            (centeredSampleRV n R S₀ (W (i, j)) f ω -
              centeredSampleRV n R S₀ (W (i, j)) (fr N) ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, ∑ i : Fin l,
            |centeredSampleRV n R S₀ (W (i, j)) f ω -
              centeredSampleRV n R S₀ (W (i, j)) (fr N) ω| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, ∑ _i : Fin l, (2 * (1 / 2 : ℝ) ^ (N + 1)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hpt_idx (i, j)
      _ = 2 * (l * m : ℝ) * (1 / 2 : ℝ) ^ (N + 1) := by simp; ring
  have htel_eq (N : ℕ) :
      (∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr N) ω) =
        (∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω) +
          ∑ r ∈ Finset.range N, (∑ j : Fin m, ∑ i : Fin l,
            (centeredSampleRV n R S₀ (W (i, j)) (fr (r + 1)) ω -
              centeredSampleRV n R S₀ (W (i, j)) (fr r) ω)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      simp only [Finset.sum_sub_distrib]
      ring
  have htel_bd (N : ℕ) :
      |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr N) ω| ≤
        |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω| +
          ∑ r ∈ Finset.range N, (lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2)) := by
    rw [htel_eq N]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun r _ ↦ (hpair_bd r).le
  have hzeta_sum : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, (lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2)) ≤
        lambda / 2 * (0.7 : ℝ) := fun N ↦ by
    have hz_summ : Summable (fun r : ℕ ↦ (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2) := by
      have hz := hasSum_zeta_two.summable
      simpa using (summable_nat_add_iff 2).2 hz
    have hsum_le : ∑ r ∈ Finset.range N, (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
        ∑' r : ℕ, (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 :=
      hz_summ.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
    calc ∑ r ∈ Finset.range N, (lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2))
        = (lambda / 2) * ∑ r ∈ Finset.range N, (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ (lambda / 2) * ∑' r : ℕ, (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (lambda / 2) * (0.7 : ℝ) :=
          mul_le_mul_of_nonneg_left zeta_two_tail_sum_lt.le (by positivity)
  set gap0 : ℝ := lambda / 2 -
    |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω|
  have hgap0 : 0 < gap0 := sub_pos.2 hr0_bd
  set δ₀ : ℝ := min gap0 (0.1 * lambda)
  have hδ₀_pos : 0 < δ₀ := lt_min hgap0 (by positivity)
  have htend : Tendsto (fun N : ℕ ↦ 2 * (l * m : ℝ) * (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have ht1 := ht.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using ht1.const_mul (2 * (l * m : ℝ))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ₀_pos)).exists
  have hsplit_f : (∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω) =
      (∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr N) ω) +
        ∑ j : Fin m, ∑ i : Fin l,
          (centeredSampleRV n R S₀ (W (i, j)) f ω -
            centeredSampleRV n R S₀ (W (i, j)) (fr N) ω) := by
    simp only [Finset.sum_sub_distrib]; ring
  have hδ₀_le' : δ₀ ≤ 0.1 * lambda := min_le_right _ _
  have hsum_le_1 :
      |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω| +
        lambda / 2 * 0.7 + δ₀ ≤ lambda := by
    have h1 : |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω| <
        lambda / 2 := hr0_bd
    linarith only [h1, hδ₀_le', hlam_pos]
  have hf_lt : |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω| < lambda := by
    calc |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω|
        ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr N) ω| +
            |∑ j : Fin m, ∑ i : Fin l,
              (centeredSampleRV n R S₀ (W (i, j)) f ω -
                centeredSampleRV n R S₀ (W (i, j)) (fr N) ω)| := by
          rw [hsplit_f]; exact abs_add_le _ _
      _ ≤ (|∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω| +
            ∑ r ∈ Finset.range N, (lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2))) +
            2 * (l * m : ℝ) * (1 / 2 : ℝ) ^ (N + 1) := add_le_add (htel_bd N) (htail_eps N)
      _ < (|∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) (fr 0) ω| +
            lambda / 2 * 0.7) + δ₀ := by
          have hz := hzeta_sum N
          linarith only [hz, hN]
      _ ≤ lambda := hsum_le_1
  exact not_lt_of_ge hflam hf_lt

private lemma chaining_aemeasurable_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {R S₀ : ℝ} {W : Ω → Pt n} (hW : pdf.IsUniform W (cube n R S₀) P (measR n))
    {u : Pt n → ℝ} (hu : Continuous u) :
    AEMeasurable (centeredSampleRV n R S₀ W u) P := by
  rw [show centeredSampleRV n R S₀ W u =
      fun ω ↦ |u (W ω)| - (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |u z| ∂measR n from
    funext fun ω ↦ centeredSampleRV_def n R S₀ W u ω]
  exact ((hu.abs.measurable.comp_aemeasurable
    hW.aemeasurable).aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable

private lemma chaining_integrable_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n : ℕ} {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → Pt n}
    (hW : pdf.IsUniform W (cube n R S₀) P (measR n)) {u : Pt n → ℝ} (hu : Continuous u) :
    Integrable (centeredSampleRV n R S₀ W u) P := by
  have hu_int : IntegrableOn (fun z ↦ |u z|) (cube n R S₀) (measR n) :=
    hu.abs.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
  have hcond : Integrable (fun z ↦ |u z|) (P.map W) := by
    rw [hW.map_eq, ProbabilityTheory.cond]
    have hvol_ne : measR n (cube n R S₀) ≠ 0 := by
      rw [volume_cube hR.le]
      exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos hR n) hS₀)).ne'
    exact hu_int.integrable.smul_measure (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hvol_ne)).ne
  have hcomp := (integrable_map_measure hcond.aestronglyMeasurable hW.aemeasurable).1 hcond
  rw [show centeredSampleRV n R S₀ W u =
      fun ω ↦ |u (W ω)| - (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |u z| ∂measR n from
    funext fun ω ↦ centeredSampleRV_def n R S₀ W u ω]
  exact hcomp.sub (integrable_const _)

private lemma chaining_E1_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞} {c α β k R S₀ δ lambda vol_neg den phi : ℝ}
    (hn : 0 < n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hk_pos : 0 < k) (hKz : ∀ z, mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k)
    (hR : 0 < R) (hS₀ : 0 < S₀) (hlam_pos : 0 < lambda)
    (hvol_pos : 0 < vol_neg)
    (hvol_eq : vol_neg = R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)))
    (hden_eq : den = 12 * (l * m : ℝ) * vol_neg + lambda)
    (hphi_eq : phi = lambda ^ 2 / den)
    {W : Fin l × Fin m → Ω → Pt n} (hW_indep : iIndepFun W P)
    (hW_unif : ∀ idx, pdf.IsUniform (W idx) (cube n R S₀) P (measR n))
    (net0 : Finset (Pt n → ℝ))
    (hnet0_sub : (net0 : Set (Pt n → ℝ)) ⊆ unitConcentratedSet n K p q R S₀ δ) :
    P.real (⋃ g ∈ net0,
        {ω | lambda / 2 ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) g ω|}) ≤
      (net0.card : ℝ) * (2 * Real.exp (-(3 / (4 * k)) * phi)) := by
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  have hsub : P.real (⋃ g ∈ net0,
      {ω | lambda / 2 ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) g ω|}) ≤
      ∑ g ∈ net0, P.real
        {ω | lambda / 2 ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) g ω|} :=
    measureReal_biUnion_finset_le net0 _
  refine hsub.trans ?_
  calc ∑ g ∈ net0, P.real
          {ω | lambda / 2 ≤
            |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) g ω|}
      ≤ ∑ _g ∈ net0, (2 * Real.exp (-(3 / (4 * k)) * phi)) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hg_mem : g ∈ unitConcentratedSet n K p q R S₀ δ := hnet0_sub hg
        have hgV := ((mem_concentratedSet_iff n K p q R S₀ δ).1
          ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hg_mem).1).1
        have hg1 := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hg_mem).2
        have hg_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec
          hreg hIdem hgV
        have hg_int : IntegrableOn g (cube n R S₀) (measR n) :=
          hg_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
        let Y : Fin l × Fin m → Ω → ℝ := fun idx ω ↦ centeredSampleRV n R S₀ (W idx) g ω
        let Fg : Pt n → ℝ :=
          fun z ↦ |g z| - (R ^ n * S₀)⁻¹ * ∫ w in cube n R S₀, |g w| ∂measR n
        have hY_eq : Y = fun idx ω ↦ Fg (W idx ω) := by
          ext idx ω
          exact centeredSampleRV_def n R S₀ (W idx) g ω
        have hY_indep : iIndepFun Y P := by
          rw [hY_eq]
          exact hW_indep.comp (fun _ ↦ Fg) fun _ ↦
            ((continuous_abs.comp hg_cont).sub continuous_const).measurable
        have hbern := thm4_3_bernstein (l := l) (m := m) hY_indep
          (σ := Real.sqrt (k * vol_neg)) (M := k) (lambda := lambda / 2)
          (fun idx ↦ chaining_aemeasurable_centered (hW_unif idx) hg_cont)
          (fun idx ↦ centeredSampleRV_mean_zero hR hS₀ (hW_unif idx) hg_int)
          (fun idx ↦ by
            rw [Real.sq_sqrt (mul_nonneg hk_pos.le hvol_pos.le)]
            have hv := lemma4_2_a hn hp hq hptop hqtop hsym hdec hreg hIdem hKz hR hS₀
              (hW_unif idx) hgV hg1
            refine hv.trans_eq ?_
            rw [hvol_eq, Real.rpow_neg hR.le, Real.rpow_neg hS₀.le, div_eq_mul_inv, mul_inv])
          (fun idx ↦ Eventually.of_forall fun ω ↦ lemma4_2_b hp hq hdec hreg hKz hR hS₀
            (W idx) hgV hg1 ω)
          (by positivity)
        refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
        have hden_eq1 :
            2 * (l * m : ℝ) * Real.sqrt (k * vol_neg) ^ 2 + (2 / 3 : ℝ) * k * (lambda / 2) =
              (k / 3) * (6 * (l * m : ℝ) * vol_neg + lambda) := by
          rw [Real.sq_sqrt (mul_nonneg hk_pos.le hvol_pos.le)]
          ring
        have hden_le1 : 6 * (l * m : ℝ) * vol_neg + lambda ≤ den := by
          rw [hden_eq]
          have : 0 ≤ (l * m : ℝ) * vol_neg := by positivity
          linarith only [this]
        rw [hden_eq1]
        have harg_eq : -((lambda / 2) ^ 2) / ((k / 3) * (6 * (l * m : ℝ) * vol_neg + lambda)) =
            -(3 / (4 * k)) * (lambda ^ 2 / (6 * (l * m : ℝ) * vol_neg + lambda)) := by
          field_simp
          ring
        rw [harg_eq]
        have hfrac : phi ≤ lambda ^ 2 / (6 * (l * m : ℝ) * vol_neg + lambda) := by
          rw [hphi_eq]
          exact div_le_div_of_nonneg_left (sq_nonneg lambda) (by positivity) hden_le1
        have hcoeff : 0 < 3 / (4 * k) := by positivity
        nlinarith only [hfrac, hcoeff]
    _ = (net0.card : ℝ) * (2 * Real.exp (-(3 / (4 * k)) * phi)) := by
        simp [nsmul_eq_mul]

private lemma chaining_E2_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞} {c α β R S₀ δ lambda vol_neg den phi : ℝ}
    (hn : 0 < n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hR : 0 < R) (hS₀ : 0 < S₀) (hlam_pos : 0 < lambda)
    (hvol_pos : 0 < vol_neg)
    (hvol_eq : vol_neg = R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)))
    (hden_eq : den = 12 * (l * m : ℝ) * vol_neg + lambda)
    (hphi_eq : phi = lambda ^ 2 / den)
    {W : Fin l × Fin m → Ω → Pt n} (hW_indep : iIndepFun W P)
    (hW_unif : ∀ idx, pdf.IsUniform (W idx) (cube n R S₀) P (measR n))
    (net : ℕ → Finset (Pt n → ℝ))
    (hnet_sub : ∀ r, (net r : Set (Pt n → ℝ)) ⊆ unitConcentratedSet n K p q R S₀ δ)
    (r : ℕ) (pairSet_r : Finset ((Pt n → ℝ) × (Pt n → ℝ)))
    (hpair_def : pairSet_r = (net (r + 1) ×ˢ net r).filter fun pr ↦
      mixedCubeNorm n R S₀ (pr.1 - pr.2) ∞ ∞ ≤ 3 * (1 / 2 : ℝ) ^ (r + 2)) :
    P.real (⋃ pr ∈ pairSet_r,
        {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
          |∑ j : Fin m, ∑ i : Fin l,
            (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
              centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|}) ≤
      2 * ((net (r + 1)).card : ℝ) * ((net r).card : ℝ) *
        Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) := by
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  have hden_pos : 0 < den := by rw [hden_eq]; positivity
  have hsub : P.real (⋃ pr ∈ pairSet_r,
      {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
        |∑ j : Fin m, ∑ i : Fin l,
          (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
            centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|}) ≤
      ∑ pr ∈ pairSet_r, P.real
        {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
          |∑ j : Fin m, ∑ i : Fin l,
            (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
              centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|} :=
    measureReal_biUnion_finset_le pairSet_r _
  have hcard_pair : (pairSet_r.card : ℝ) ≤ ((net (r + 1)).card : ℝ) * ((net r).card : ℝ) := by
    have hc : pairSet_r.card ≤ (net (r + 1) ×ˢ net r).card := by
      rw [hpair_def]; exact Finset.card_filter_le _ _
    rw [Finset.card_product] at hc
    exact_mod_cast hc
  have hterm_le : ∀ pr ∈ pairSet_r, P.real
      {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
        |∑ j : Fin m, ∑ i : Fin l,
          (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
            centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|} ≤
      2 * Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) := by
    intro pr hp_mem
    rw [hpair_def] at hp_mem
    obtain ⟨hp_prod, hp_dist⟩ := Finset.mem_filter.1 hp_mem
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp_prod
    have hp1_mem := hnet_sub (r + 1) hp1
    have hp2_mem := hnet_sub r hp2
    have hp1V := ((mem_concentratedSet_iff n K p q R S₀ δ).1
      ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hp1_mem).1).1
    have hp2V := ((mem_concentratedSet_iff n K p q R S₀ δ).1
      ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hp2_mem).1).1
    have hp1_n := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hp1_mem).2
    have hp2_n := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hp2_mem).2
    have hp1_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg
      hIdem hp1V
    have hp2_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg
      hIdem hp2V
    let Y : Fin l × Fin m → Ω → ℝ := fun idx ω ↦
      centeredSampleRV n R S₀ (W idx) pr.1 ω - centeredSampleRV n R S₀ (W idx) pr.2 ω
    let Fp : Pt n → ℝ := fun z ↦
      (|pr.1 z| - (R ^ n * S₀)⁻¹ * ∫ w in cube n R S₀, |pr.1 w| ∂measR n) -
      (|pr.2 z| - (R ^ n * S₀)⁻¹ * ∫ w in cube n R S₀, |pr.2 w| ∂measR n)
    have hY_eq : Y = fun idx ω ↦ Fp (W idx ω) := by
      ext idx ω
      simp only [Y, centeredSampleRV_def, Fp]
    have hY_indep : iIndepFun Y P := by
      rw [hY_eq]
      exact hW_indep.comp (fun _ ↦ Fp) fun _ ↦
        (((continuous_abs.comp hp1_cont).sub continuous_const).sub
          ((continuous_abs.comp hp2_cont).sub continuous_const)).measurable
    set eps : ℝ := 3 * (1 / 2 : ℝ) ^ (r + 2)
    have hbern := thm4_3_bernstein (l := l) (m := m) hY_indep
      (σ := Real.sqrt (2 * vol_neg * eps)) (M := 2 * eps)
      (lambda := lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2))
      (fun idx ↦ (chaining_aemeasurable_centered (hW_unif idx) hp1_cont).sub
        (chaining_aemeasurable_centered (hW_unif idx) hp2_cont))
      (fun idx ↦ by
        dsimp only [Y]
        rw [integral_sub (chaining_integrable_centered hR hS₀ (hW_unif idx) hp1_cont)
            (chaining_integrable_centered hR hS₀ (hW_unif idx) hp2_cont),
          centeredSampleRV_mean_zero hR hS₀ (hW_unif idx)
            (hp1_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)),
          centeredSampleRV_mean_zero hR hS₀ (hW_unif idx)
            (hp2_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)),
          sub_zero])
      (fun idx ↦ by
        rw [Real.sq_sqrt (by positivity)]
        have hv := lemma4_2_c hn hp hq hptop hqtop hsym hdec hreg hIdem hR hS₀ (hW_unif idx)
          hp1V hp1_n hp2V hp2_n
        refine hv.trans ?_
        have hvol_inv : 2 / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) = 2 * vol_neg := by
          rw [hvol_eq, Real.rpow_neg hR.le, Real.rpow_neg hS₀.le, div_eq_mul_inv, mul_inv]
        rw [hvol_inv]
        exact mul_le_mul_of_nonneg_left hp_dist (by positivity))
      (fun idx ↦ by
        filter_upwards [lemma4_2_d_repaired hn hp hq hptop hqtop hsym hdec hreg hIdem hR hS₀
          (hW_unif idx) hp1V hp2V] with ω hω
        exact hω.trans (mul_le_mul_of_nonneg_left hp_dist zero_le_two))
      (by positivity)
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    set r2 : ℝ := ((r + 2 : ℕ) : ℝ)
    have hden_bound :
        2 * (l * m : ℝ) * Real.sqrt (2 * vol_neg * eps) ^ 2 +
          (2 / 3 : ℝ) * (2 * eps) * (lambda / (2 * r2 ^ 2)) ≤
        ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) * den := by
      rw [Real.sq_sqrt (by positivity)]
      have hr2_ge1 : 1 ≤ r2 ^ 2 := by
        have : (1 : ℝ) ≤ r2 := by dsimp only [r2]; norm_cast; omega
        exact one_le_pow₀ this
      have h1 : 4 * (l * m : ℝ) * vol_neg * eps =
          (1 / 2 : ℝ) ^ (r + 1) * (6 * (l * m : ℝ) * vol_neg) := by
        dsimp only [eps]
        rw [pow_succ (1 / 2 : ℝ) (r + 1)]
        ring
      have h2 : (2 / 3 : ℝ) * (2 * eps) * (lambda / (2 * r2 ^ 2)) ≤
          (1 / 2 : ℝ) ^ (r + 1) * lambda := by
        dsimp only [eps]
        have heq : (2 / 3 : ℝ) * (2 * (3 * (1 / 2 : ℝ) ^ (r + 2))) * (lambda / (2 * r2 ^ 2)) =
            (1 / 2 : ℝ) ^ (r + 1) * lambda / r2 ^ 2 := by
          rw [pow_succ (1 / 2 : ℝ) (r + 1)]
          ring
        rw [heq]
        exact div_le_self (by positivity) hr2_ge1
      have h3 : (1 / 2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      have hcalc : 2 * (l * m : ℝ) * (2 * vol_neg * eps) =
          4 * (l * m : ℝ) * vol_neg * eps := by ring
      rw [hcalc, h1]
      calc (1 / 2 : ℝ) ^ (r + 1) * (6 * (l * m : ℝ) * vol_neg) +
            (2 / 3 : ℝ) * (2 * eps) * (lambda / (2 * r2 ^ 2))
          ≤ (1 / 2 : ℝ) ^ (r + 1) * (6 * (l * m : ℝ) * vol_neg) +
              (1 / 2 : ℝ) ^ (r + 1) * lambda := add_le_add le_rfl h2
        _ = (1 / 2 : ℝ) ^ (r + 1) * (6 * (l * m : ℝ) * vol_neg + lambda) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (r + 1) * den := by
            have hden' : 6 * (l * m : ℝ) * vol_neg + lambda ≤ den := by
              rw [hden_eq]
              have : 0 ≤ (l * m : ℝ) * vol_neg := by positivity
              linarith only [this]
            exact mul_le_mul_of_nonneg_left hden' (by positivity)
        _ = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * den := by rw [h3]
    have hden_left_pos :
        0 < 2 * (l * m : ℝ) * Real.sqrt (2 * vol_neg * eps) ^ 2 +
          (2 / 3 : ℝ) * (2 * eps) * (lambda / (2 * r2 ^ 2)) := by
      have h1 : 0 < (2 / 3 : ℝ) * (2 * eps) * (lambda / (2 * r2 ^ 2)) := by positivity
      have h2 : 0 ≤ 2 * (l * m : ℝ) * Real.sqrt (2 * vol_neg * eps) ^ 2 := by positivity
      linarith only [h1, h2]
    have hfrac : (lambda / (2 * r2 ^ 2)) ^ 2 / ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * den) ≤
        (lambda / (2 * r2 ^ 2)) ^ 2 /
          (2 * (l * m : ℝ) * Real.sqrt (2 * vol_neg * eps) ^ 2 +
            (2 / 3 : ℝ) * (2 * eps) * (lambda / (2 * r2 ^ 2))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_left_pos hden_bound
    have harg_eq : -((lambda / (2 * r2 ^ 2)) ^ 2) /
        ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * den) =
        -((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * r2 ^ 4)) * phi := by
      rw [Real.rpow_natCast, zpow_neg, zpow_natCast, hphi_eq]
      field_simp
      ring
    rw [← harg_eq, neg_div, neg_div]
    exact neg_le_neg hfrac
  calc P.real (⋃ pr ∈ pairSet_r,
          {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
            |∑ j : Fin m, ∑ i : Fin l,
              (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
                centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|})
      ≤ ∑ pr ∈ pairSet_r, P.real {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
          |∑ j : Fin m, ∑ i : Fin l,
            (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
              centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|} := hsub
    _ ≤ ∑ _pr ∈ pairSet_r,
          2 * Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) :=
        Finset.sum_le_sum hterm_le
    _ = (pairSet_r.card : ℝ) *
          (2 * Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi)) :=
        by simp
    _ ≤ (((net (r + 1)).card : ℝ) * ((net r).card : ℝ)) *
          (2 * Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi)) :=
        mul_le_mul_of_nonneg_right hcard_pair (by positivity)
    _ = 2 * ((net (r + 1)).card : ℝ) * ((net r).card : ℝ) *
          Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) :=
        by ring

private lemma chaining_C3_le {n : ℕ} (hn : 0 < n) {p q : ℝ≥0∞} {δ C₀ C₁ M_lin k expDen r_min G
    R S₀ D : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM_lin : 0 ≤ M_lin) (hδ1 : δ < 1)
    (hk_pos : 0 < k) (hp_pos : 0 < p.toReal) (hq_pos : 0 < q.toReal)
    (hexpDen_eq : expDen = (n : ℝ) / p.toReal + 1 / q.toReal)
    (hr_min_pos : 0 < r_min) (hr_min_le1 : r_min ≤ 1)
    (hr_min_le : r_min ≤ ((1 - δ) ^ 2 / k) ^ ((n ^ 2 + n : ℝ) / expDen))
    (hG_ge : ((1 + Real.sqrt 2) * C₀ * (3 ^ (n + 1) + 2 * C₁) * M_lin + 9) / r_min ≤ G)
    (hR : 0 < R) (hS₀ : 0 < S₀) (hD_nn : 0 ≤ D) (hDk : D ≤ k / (1 - δ))
    {f₀ : Pt n → ℝ} (hf₀_meas : AEStronglyMeasurable f₀ (measR n))
    (hf₀_bd : ∀ z ∈ cube n R S₀, |f₀ z| ≤ D)
    (hconc_low : 1 - δ ≤ mixedCubeNorm n R S₀ f₀ p q) :
    (1 + Real.sqrt 2) * (C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin) + 9 ≤
      G * (R + S₀) ^ (n ^ 2 + n) := by
  set C₃ : ℝ := C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin
  set A_lin : ℝ := (1 + Real.sqrt 2) * C₀ * (3 ^ (n + 1) + 2 * C₁) * M_lin + 9
  have hA_nn : 0 ≤ A_lin := by positivity
  have hn_pow : n + 1 ≤ n ^ 2 + n := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  rcases le_or_gt (1 : ℝ) (R + S₀) with hRS1 | hRS1
  · have hRS3 : R + S₀ + 2 ≤ 3 * (R + S₀) := by linarith only [hRS1]
    have h1 : (R + S₀ + 2) ^ (n + 1) ≤ (3 * (R + S₀)) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hRS3 _
    have h2 : (3 * (R + S₀)) ^ (n + 1) = 3 ^ (n + 1) * (R + S₀) ^ (n + 1) := mul_pow _ _ _
    have h3 : (R + S₀) ^ (n + 1) ≤ (R + S₀) ^ (n ^ 2 + n) :=
      pow_le_pow_right₀ hRS1 hn_pow
    have h4 : (1 : ℝ) ≤ (R + S₀) ^ (n ^ 2 + n) := one_le_pow₀ hRS1
    have hbr : (R + S₀ + 2) ^ (n + 1) + 2 * C₁ ≤
        (3 ^ (n + 1) + 2 * C₁) * (R + S₀) ^ (n ^ 2 + n) := by
      calc (R + S₀ + 2) ^ (n + 1) + 2 * C₁
          ≤ 3 ^ (n + 1) * (R + S₀) ^ (n ^ 2 + n) + 2 * C₁ * 1 := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (n + 1)]
        _ ≤ 3 ^ (n + 1) * (R + S₀) ^ (n ^ 2 + n) + 2 * C₁ * (R + S₀) ^ (n ^ 2 + n) := by
            gcongr
        _ = (3 ^ (n + 1) + 2 * C₁) * (R + S₀) ^ (n ^ 2 + n) := by ring
    have hmain : (1 + Real.sqrt 2) * C₃ + 9 ≤ A_lin * (R + S₀) ^ (n ^ 2 + n) := by
      calc (1 + Real.sqrt 2) * C₃ + 9
          = (1 + Real.sqrt 2) * C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin + 9 := by
            dsimp only [C₃]; ring
        _ ≤ (1 + Real.sqrt 2) * C₀ * ((3 ^ (n + 1) + 2 * C₁) * (R + S₀) ^ (n ^ 2 + n)) *
              M_lin + 9 * (R + S₀) ^ (n ^ 2 + n) := by
            refine add_le_add ?_ (by nlinarith [h4])
            gcongr
        _ = A_lin * (R + S₀) ^ (n ^ 2 + n) := by dsimp only [A_lin]; ring
    have hA_le_G : A_lin ≤ G := (le_div_self hA_nn hr_min_pos hr_min_le1).trans hG_ge
    exact hmain.trans (mul_le_mul_of_nonneg_right hA_le_G (pow_nonneg (by positivity) _))
  · have hRS3 : R + S₀ + 2 ≤ 3 := by linarith only [hRS1]
    have h1 : (R + S₀ + 2) ^ (n + 1) ≤ (3 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hRS3 _
    have hmain : (1 + Real.sqrt 2) * C₃ + 9 ≤ A_lin := by
      calc (1 + Real.sqrt 2) * C₃ + 9
          = (1 + Real.sqrt 2) * C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin + 9 := by
            dsimp only [C₃]; ring
        _ ≤ (1 + Real.sqrt 2) * C₀ * (3 ^ (n + 1) + 2 * C₁) * M_lin + 9 := by gcongr
        _ = A_lin := by dsimp only [A_lin]
    have hvol_top := mixedCubeNorm_le_vol_mul_top (p := p) (q := q) hR.le hS₀.le
      hf₀_meas hD_nn hf₀_bd
    have hrp1 : R ^ ((n : ℝ) / p.toReal) ≤ (R + S₀) ^ ((n : ℝ) / p.toReal) :=
      Real.rpow_le_rpow hR.le (by linarith only [hS₀]) (by positivity)
    have hrp2 : S₀ ^ (1 / q.toReal) ≤ (R + S₀) ^ (1 / q.toReal) :=
      Real.rpow_le_rpow hS₀.le (by linarith only [hR]) (by positivity)
    have hRS_pow : R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal) ≤ (R + S₀) ^ expDen := by
      calc R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)
          ≤ (R + S₀) ^ ((n : ℝ) / p.toReal) * (R + S₀) ^ (1 / q.toReal) := by gcongr
        _ = (R + S₀) ^ expDen := by
            rw [← Real.rpow_add (by positivity : 0 < R + S₀), hexpDen_eq]
    have hexpDen_pos : 0 < expDen := by rw [hexpDen_eq]; positivity
    have hlower_exp : (1 - δ) ^ 2 / k ≤ (R + S₀) ^ expDen := by
      have h1d_pos : 0 < 1 - δ := sub_pos.2 hδ1
      have hstep : 1 - δ ≤ (R + S₀) ^ expDen * (k / (1 - δ)) := by
        calc 1 - δ ≤ mixedCubeNorm n R S₀ f₀ p q := hconc_low
          _ ≤ D * R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal) := hvol_top
          _ = D * (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) := by ring
          _ ≤ (k / (1 - δ)) * (R + S₀) ^ expDen := by gcongr
          _ = (R + S₀) ^ expDen * (k / (1 - δ)) := by ring
      rw [div_le_iff₀ hk_pos]
      calc (1 - δ) ^ 2 = (1 - δ) * (1 - δ) := sq _
        _ ≤ ((R + S₀) ^ expDen * (k / (1 - δ))) * (1 - δ) := by gcongr
        _ = (R + S₀) ^ expDen * k := by field_simp
    have hr_min_le_RS : r_min ≤ (R + S₀) ^ (n ^ 2 + n) := by
      have hexp_nn : 0 ≤ (n ^ 2 + n : ℝ) / expDen := by positivity
      have hpow := Real.rpow_le_rpow (by positivity) hlower_exp hexp_nn
      rw [← Real.rpow_mul (by positivity : 0 ≤ R + S₀),
        mul_div_cancel₀ _ hexpDen_pos.ne'] at hpow
      have hpow_nat : (R + S₀) ^ ((n : ℝ) ^ 2 + n) = (R + S₀) ^ (n ^ 2 + n) := by
        rw [show ((n : ℝ) ^ 2 + n) = ((n ^ 2 + n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact hr_min_le.trans (hpow.trans_eq hpow_nat)
    calc (1 + Real.sqrt 2) * C₃ + 9
        ≤ A_lin := hmain
      _ = (A_lin / r_min) * r_min := by field_simp
      _ ≤ G * (R + S₀) ^ (n ^ 2 + n) :=
          mul_le_mul hG_ge hr_min_le_RS hr_min_pos.le
            ((div_nonneg (by positivity) hr_min_pos.le).trans hG_ge)

/-- Exponential chaining tail bound on `V(R, S₀, δ)`: for any `n ≥ 1`, `1 ≤ p, q < ∞`,
`0 < δ < 1`, `R, S₀ > 0`, and i.i.d. uniform samples `W (i, j)` on `cube n R S₀`, with
`k = max 1 (sup_{x, y} ‖K(x, y, ·, ·)‖_{L^{p', q'}})` (guarding division by `k` when `K = 0`),
there exist positive constants `G, C₂` depending only on `n, p, q, K, δ` such that for all
`l, m : ℕ` and `lambda ≥ 0`,
`P.real {ω | ∃ f ∈ V(R, S₀, δ), lambda ≤ |∑ j, ∑ i, Z_{i, j}(f) ω|} ≤
  3 * a * exp(-b * lambda^2 / (12 l m R^{-n/p} S₀^{-1/q} + lambda))`,
where `a = exp(G * (R + S₀)^(n^2 + n))` and `b = min (√2 * C₂) (3 / (4 * k))`. For `lambda = 0`
or small `lambda` where `C₂ * φ - C₃ < 6`, the right-hand side is at least `3 * exp(6 * √2) > 1`,
so the bound holds unconditionally for all `lambda ≥ 0`. -/
theorem lemma4_3_chaining {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β δ : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ G C₂ k : ℝ, 0 < G ∧ 0 < C₂ ∧ 1 ≤ k ∧
      (∀ z, mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k) ∧
      ∀ {l m : ℕ} {R S₀ lambda : ℝ}, 0 < R → 0 < S₀ → 0 ≤ lambda →
        ∀ {W : Fin l × Fin m → Ω → (Fin n → ℝ) × ℝ},
          iIndepFun W P →
          (∀ idx,
            pdf.IsUniform (W idx) (cube n R S₀) P ((volume : Measure (Fin n → ℝ)).prod volume)) →
          let a : ℝ := Real.exp (G * (R + S₀) ^ (n ^ 2 + n))
          let b : ℝ := min (Real.sqrt 2 * C₂) (3 / (4 * k))
          P.real {ω | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
              lambda ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω|} ≤
            3 * a * Real.exp
              (-b * lambda ^ 2 / (12 * (l * m : ℝ) * R ^ (-((n : ℝ) / p.toReal)) *
                S₀ ^ (-(1 / q.toReal)) + lambda)) := by
  classical
  obtain ⟨C₀, C₁, k₀, hC₀, hC₁, hk₀, hKz₀, hcov⟩ :=
    remark3_5_covering_bound hn hp hq hptop hqtop hsym hdec hreg hIdem hδ1
  set k : ℝ := max 1 k₀
  have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hk_pos : 0 < k := zero_lt_one.trans_le hk1
  have hKz (z : Pt n) : mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k :=
    (hKz₀ z).trans (le_max_right 1 k₀)
  set D_max : ℝ := max 1 (k / (1 - δ))
  have hDmax_ge1 : 1 ≤ D_max := le_max_left _ _
  have hlogD_nn : 0 ≤ Real.log D_max := Real.log_nonneg hDmax_ge1
  set C₂ : ℝ := Real.exp 4 / (32 * 1024) * (Real.log 2 / ((n : ℝ) + 3)) ^ 4
  have hC₂ : 0 < C₂ := by
    have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  set M_lin : ℝ := 4 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + 2 * Real.log D_max + 2
  have hM_lin_pos : 0 < M_lin := by positivity
  have hp_pos : 0 < p.toReal :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hptop hp)
  have hq_pos : 0 < q.toReal :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hqtop hq)
  set expDen : ℝ := (n : ℝ) / p.toReal + 1 / q.toReal
  have hexpDen_pos : 0 < expDen := by positivity
  set r_min : ℝ := min 1 (((1 - δ) ^ 2 / k) ^ ((n ^ 2 + n : ℝ) / expDen))
  have hr_min_pos : 0 < r_min :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos (sub_pos.2 hδ1)) hk_pos) _)
  have hr_min_le1 : r_min ≤ 1 := min_le_left _ _
  set G : ℝ := ((1 + Real.sqrt 2) * C₀ * (3 ^ (n + 1) + 2 * C₁) * M_lin + 9) / r_min + 1
  have hG : 0 < G := by positivity
  refine ⟨G, C₂, k, hG, hC₂, hk1, hKz, ?_⟩
  intro l m R S₀ lambda hR hS₀ hlam W hW_indep hW_unif
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  dsimp only
  set a : ℝ := Real.exp (G * (R + S₀) ^ (n ^ 2 + n))
  set b : ℝ := min (Real.sqrt 2 * C₂) (3 / (4 * k))
  have hb_nn : 0 ≤ b := le_min (by positivity) (by positivity)
  have ha_ge1 : 1 ≤ a := Real.one_le_exp (by positivity)
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by linarith)
  rcases Set.eq_empty_or_nonempty (unitConcentratedSet n K p q R S₀ δ) with hEmpty | ⟨f₀, hf₀⟩
  · have hE_empty :
        {ω | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
          lambda ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω|} = ∅ := by
      ext ω
      simp [hEmpty]
    rw [hE_empty, measureReal_empty]
    positivity
  set vol_neg : ℝ := R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal))
  have hvol_pos : 0 < vol_neg := mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hS₀ _)
  set den : ℝ := 12 * (l * m : ℝ) * vol_neg + lambda
  have hden_pos : 0 < den := by positivity
  have hden_eq : 12 * (l * m : ℝ) * R ^ (-((n : ℝ) / p.toReal)) * S₀ ^ (-(1 / q.toReal)) +
      lambda = den := by
    dsimp only [den, vol_neg]; ring
  rw [hden_eq]
  set phi : ℝ := lambda ^ 2 / den
  have hphi_pos : 0 < phi := div_pos (sq_pos_of_pos hlam_pos) hden_pos
  set D : ℝ := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
    (1 - δ)
  obtain ⟨hD_le_k, hf_cube_bd, hcov_eps⟩ := hcov R S₀ hR.le hS₀.le
  have hD_le_Dmax : D ≤ D_max :=
    (hD_le_k.trans (div_le_div_of_nonneg_right (le_max_right 1 k₀) (sub_pos.2 hδ1).le)).trans
      (le_max_right 1 (k / (1 - δ)))
  choose net hnet_sub hnet_cov hnet_card using fun r : ℕ ↦
    hcov_eps ((1 / 2 : ℝ) ^ (r + 1)) (by positivity)
  set C₃ : ℝ := C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hC₃_le_G9 : (1 + Real.sqrt 2) * C₃ + 9 ≤ G * (R + S₀) ^ (n ^ 2 + n) := by
    have h0_mem : (0 : Pt n) ∈ cube n R S₀ := by
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Set.mem_Icc]
      exact ⟨fun _ ↦ ⟨by linarith [hR], by linarith [hR]⟩, by linarith [hS₀], by linarith [hS₀]⟩
    have hD_nn : 0 ≤ D := (abs_nonneg _).trans ((hf_cube_bd f₀ hf₀).1 0 h0_mem)
    have hDk : D ≤ k / (1 - δ) :=
      hD_le_k.trans (div_le_div_of_nonneg_right (le_max_right 1 k₀) (sub_pos.2 hδ1).le)
    have hf₀_conc := (mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀
    have hf₀V := (mem_concentratedSet_iff n K p q R S₀ δ).1 hf₀_conc.1
    have hconc_low : 1 - δ ≤ mixedCubeNorm n R S₀ f₀ p q := by
      simpa [hf₀_conc.2] using hf₀V.2
    exact chaining_C3_le hn hC₀.le hC₁.le hM_lin_pos.le hδ1 hk_pos hp_pos hq_pos rfl
      hr_min_pos hr_min_le1 (min_le_right _ _) (by dsimp only [G]; linarith) hR hS₀ hD_nn hDk
      ((memMixedFun_iff _ _ _ _).1 hf₀V.1.1).1 (hf_cube_bd f₀ hf₀).1 hconc_low
  have hC₃_le_G : (1 + Real.sqrt 2) * C₃ ≤ G * (R + S₀) ^ (n ^ 2 + n) := by
    linarith only [hC₃_le_G9]
  by_cases hbig : C₂ * phi - C₃ < 6
  · have hbr_lt : b * phi < 6 * Real.sqrt 2 + Real.sqrt 2 * C₃ := by
      calc b * phi
          ≤ (Real.sqrt 2 * C₂) * phi :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hphi_pos.le
        _ = Real.sqrt 2 * (C₂ * phi) := by ring
        _ < Real.sqrt 2 * (C₃ + 6) := by gcongr; linarith only [hbig]
        _ = 6 * Real.sqrt 2 + Real.sqrt 2 * C₃ := by ring
    have hexp_ge : 1 ≤ 3 * a * Real.exp (-b * phi) := by
      have harg : 0 ≤ G * (R + S₀) ^ (n ^ 2 + n) + (-b * phi) := by
        have hsq : Real.sqrt 2 < 1.5 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h1 : 6 * Real.sqrt 2 < 9 := by linarith only [hsq]
        have hC₃_le' : Real.sqrt 2 * C₃ ≤ (1 + Real.sqrt 2) * C₃ := by
          rw [add_mul, one_mul]
          exact le_add_of_nonneg_left hC₃_nn
        have hlt : b * phi < G * (R + S₀) ^ (n ^ 2 + n) :=
          hbr_lt.trans_le ((add_le_add h1.le hC₃_le').trans_eq (add_comm _ _) |>.trans hC₃_le_G9)
        rw [neg_mul, ← sub_eq_add_neg]
        exact sub_nonneg.2 hlt.le
      have hprod : 1 ≤ a * Real.exp (-b * phi) := by
        rw [show a * Real.exp (-b * phi) = Real.exp (G * (R + S₀) ^ (n ^ 2 + n) + (-b * phi)) from
          (Real.exp_add _ _).symm]
        exact Real.one_le_exp harg
      linarith only [hprod]
    have hgoal_eq : -b * lambda ^ 2 / den = -b * phi := by dsimp only [phi]; ring
    rw [hgoal_eq]
    exact measureReal_le_one.trans hexp_ge
  · push Not at hbig
    have hgap_pos : 0 < C₂ * phi - C₃ := by linarith only [hbig]
    let NullCube : Set Ω := ⋃ idx : Fin l × Fin m, W idx ⁻¹' (cube n R S₀)ᶜ
    have hNullCube : P NullCube = 0 := chaining_nullCube hW_unif
    let E : Set Ω := {ω | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
      lambda ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) f ω|}
    let E₁ : Set Ω := ⋃ g ∈ net 0,
      {ω | lambda / 2 ≤ |∑ j : Fin m, ∑ i : Fin l, centeredSampleRV n R S₀ (W (i, j)) g ω|}
    let pairSet (r : ℕ) : Finset ((Pt n → ℝ) × (Pt n → ℝ)) :=
      (net (r + 1) ×ˢ net r).filter fun pr ↦
        mixedCubeNorm n R S₀ (pr.1 - pr.2) ∞ ∞ ≤ 3 * (1 / 2 : ℝ) ^ (r + 2)
    let E₂ : ℕ → Set Ω := fun r ↦ ⋃ pr ∈ pairSet r,
      {ω | lambda / (2 * ((r + 2 : ℕ) : ℝ) ^ 2) ≤
        |∑ j : Fin m, ∑ i : Fin l,
          (centeredSampleRV n R S₀ (W (i, j)) pr.1 ω -
            centeredSampleRV n R S₀ (W (i, j)) pr.2 ω)|}
    have hcov_sub : E \ NullCube ⊆ E₁ ∪ ⋃ r : ℕ, E₂ r :=
      chaining_cov_inclusion hn hp hq hptop hqtop hsym hdec hreg hIdem hR hS₀ hlam_pos W net
        hnet_sub hnet_cov pairSet (fun _ ↦ rfl)
    have hE₁_prob : P.real E₁ ≤
        ((net 0).card : ℝ) * (2 * Real.exp (-(3 / (4 * k)) * phi)) :=
      chaining_E1_prob hn hp hq hptop hqtop hsym hdec hreg hIdem hk_pos hKz hR hS₀ hlam_pos
        hvol_pos rfl rfl rfl hW_indep hW_unif (net 0) (hnet_sub 0)
    have hE₂_prob (r : ℕ) : P.real (E₂ r) ≤
        2 * ((net (r + 1)).card : ℝ) * ((net r).card : ℝ) *
          Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) :=
      chaining_E2_prob hn hp hq hptop hqtop hsym hdec hreg hIdem hR hS₀ hlam_pos hvol_pos rfl rfl
        rfl hW_indep hW_unif net hnet_sub r (pairSet r) rfl
    have hlog8_le : Real.log (8 * D_max) ≤ 3 + Real.log D_max := by
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]
      have hlog2_lt := Real.log_two_lt_d9
      push_cast
      linarith only [hlog2_lt]
    have hnet0_le : ((net 0).card : ℝ) ≤ Real.exp C₃ := by
      refine (hnet_card 0).trans (Real.exp_le_exp.2 ?_)
      have hpow0 : ((1 / 2 : ℝ) ^ (0 + 1)) ^ (-((n + 1 : ℝ) / (n + 2 : ℝ))) ≤ 2 := by
        rw [pow_one, one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two
          (show ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 by
            rw [div_le_one (by positivity)]
            linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      have hlog0 : Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (0 + 1))) ≤ M_lin := by
        have h8D : 8 * D / (1 / 2 : ℝ) ^ (0 + 1) ≤ 8 * D_max * 2 := by
          rw [pow_one, div_eq_mul_inv, one_div, inv_inv]; gcongr
        have hmax : max 1 (8 * D / (1 / 2 : ℝ) ^ (0 + 1)) ≤ 8 * D_max * 2 :=
          max_le (by nlinarith only [hDmax_ge1]) h8D
        calc Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (0 + 1)))
            ≤ Real.log (8 * D_max * 2) := Real.log_le_log (by positivity) hmax
          _ = Real.log (8 * D_max) + Real.log 2 := Real.log_mul (by positivity) two_ne_zero
          _ ≤ (3 + Real.log D_max) + 1 :=
              add_le_add hlog8_le (by linarith only [Real.log_two_lt_d9])
          _ ≤ M_lin := by
              have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              dsimp only [M_lin]
              nlinarith only [hn0, hlogD_nn]
      calc C₀ * ((R + S₀ + 2) ^ (n + 1) + C₁ * ((1 / 2 : ℝ) ^ (0 + 1)) ^ (-((n + 1 : ℝ) /
              (n + 2 : ℝ)))) * Real.log (max 1 (8 * D / (1 / 2 : ℝ) ^ (0 + 1)))
          ≤ C₀ * ((R + S₀ + 2) ^ (n + 1) + 2 * C₁) * M_lin := by
            have hbr : (R + S₀ + 2) ^ (n + 1) + C₁ * ((1 / 2 : ℝ) ^ (0 + 1)) ^
                (-((n + 1 : ℝ) / (n + 2 : ℝ))) ≤ (R + S₀ + 2) ^ (n + 1) + 2 * C₁ :=
              add_le_add le_rfl (by
                calc C₁ * ((1 / 2 : ℝ) ^ (0 + 1)) ^ (-((n + 1 : ℝ) / (n + 2 : ℝ)))
                    ≤ C₁ * 2 := mul_le_mul_of_nonneg_left hpow0 hC₁.le
                  _ = 2 * C₁ := by ring)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbr hC₀.le) hlog0
              (Real.log_nonneg (le_max_left _ _)) (by positivity)
        _ = C₃ := rfl
    have hE₁_le : P.real E₁ ≤ 2 * a * Real.exp (-b * phi) := by
      have h1 : ((net 0).card : ℝ) ≤ a := hnet0_le.trans (Real.exp_le_exp.2 (by
        have h0 : 0 ≤ Real.sqrt 2 * C₃ := by positivity
        linarith only [h0, hC₃_le_G, show 0 ≤ C₃ from hC₃_nn]))
      have h2 : Real.exp (-(3 / (4 * k)) * phi) ≤ Real.exp (-b * phi) := by
        refine Real.exp_le_exp.2 ?_
        have hm := min_le_right (Real.sqrt 2 * C₂) (3 / (4 * k))
        nlinarith only [hm, hphi_pos]
      calc P.real E₁
          ≤ ((net 0).card : ℝ) * (2 * Real.exp (-(3 / (4 * k)) * phi)) := hE₁_prob
        _ ≤ a * (2 * Real.exp (-b * phi)) := by gcongr
        _ = 2 * a * Real.exp (-b * phi) := by ring
    set u : ℝ := (2 : ℝ) ^ (((n : ℝ) + 2) / ((n : ℝ) + 3))
    have hu_gt1 : 1 < u := Real.one_lt_rpow one_lt_two (by positivity)
    have hpair_prod_le (r : ℕ) :
        ((net (r + 1)).card : ℝ) * ((net r).card : ℝ) ≤ Real.exp (u ^ (r + 2) * C₃) := by
      have hm1 := chaining_cov_exp_le (n := n) (C₀ := C₀) (C₁ := C₁) (M_lin := M_lin) (D := D)
        (D_max := D_max) (R := R) (S₀ := S₀) (C₃ := C₃) hC₀ hC₁ hD_le_Dmax hDmax_ge1 hlog8_le
        rfl rfl hR.le hS₀.le (r := r) (m := r + 1) le_rfl
      have hm0 := chaining_cov_exp_le (n := n) (C₀ := C₀) (C₁ := C₁) (M_lin := M_lin) (D := D)
        (D_max := D_max) (R := R) (S₀ := S₀) (C₃ := C₃) hC₀ hC₁ hD_le_Dmax hDmax_ge1 hlog8_le
        rfl rfl hR.le hS₀.le (r := r) (m := r) (Nat.le_succ r)
      have h1 : ((net (r + 1)).card : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * u ^ (r + 2) * C₃) :=
        (hnet_card (r + 1)).trans (Real.exp_le_exp.2 hm1)
      have h2 : ((net r).card : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * u ^ (r + 2) * C₃) :=
        (hnet_card r).trans (Real.exp_le_exp.2 hm0)
      calc ((net (r + 1)).card : ℝ) * ((net r).card : ℝ)
          ≤ Real.exp ((1 / 2 : ℝ) * u ^ (r + 2) * C₃) *
              Real.exp ((1 / 2 : ℝ) * u ^ (r + 2) * C₃) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (u ^ (r + 2) * C₃) := by
            rw [← Real.exp_add]; congr 1; ring
    have hE₂_le (r : ℕ) : P.real (E₂ r) ≤ 2 * Real.exp (-(u ^ (r + 2) * (C₂ * phi - C₃))) := by
      have hexp_ge : u ^ (r + 2) * C₂ ≤
          (2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4) :=
        chaining_bern_exp_ge n r
      have harg_le : u ^ (r + 2) * C₃ -
          ((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi ≤
          -(u ^ (r + 2) * (C₂ * phi - C₃)) := by
        have hmul := mul_le_mul_of_nonneg_right hexp_ge hphi_pos.le
        nlinarith only [hmul]
      calc P.real (E₂ r)
          ≤ 2 * ((net (r + 1)).card : ℝ) * ((net r).card : ℝ) *
              Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) :=
            hE₂_prob r
        _ = 2 * (((net (r + 1)).card : ℝ) * ((net r).card : ℝ)) *
              Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) := by
            ring
        _ ≤ 2 * Real.exp (u ^ (r + 2) * C₃) *
              Real.exp (-((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) := by
            gcongr
            exact hpair_prod_le r
        _ = 2 * Real.exp (u ^ (r + 2) * C₃ -
              ((2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (4 * ((r + 2 : ℕ) : ℝ) ^ 4)) * phi) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ 2 * Real.exp (-(u ^ (r + 2) * (C₂ * phi - C₃))) := by
            gcongr
    set v : ℝ := C₂ * phi - C₃
    obtain ⟨hsumm_exp, hsum_exp_le⟩ := tsum_exp_neg_rpow_le hu_gt1 hgap_pos
    have hE₂_summ : Summable (fun r : ℕ ↦ P.real (E₂ r)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE₂_le (hsumm_exp.mul_left 2)
    have hE₂_meas_ne_top : ∑' r : ℕ, P (E₂ r) ≠ ∞ := by
      have hsumm_nn : Summable (fun r : ℕ ↦ (P.real (E₂ r)).toNNReal) :=
        Summable.toNNReal hE₂_summ
      have hsum_nn_ne : ∑' r : ℕ, ((P.real (E₂ r)).toNNReal : ℝ≥0∞) ≠ ∞ := by
        rw [← ENNReal.coe_tsum hsumm_nn]
        exact ENNReal.coe_ne_top
      have hle_nn : ∑' r : ℕ, P (E₂ r) ≤ ∑' r : ℕ, ((P.real (E₂ r)).toNNReal : ℝ≥0∞) :=
        tsum_le_tsum fun r ↦ le_of_eq
          (by simp [Measure.real_def, ENNReal.coe_toNNReal (measure_ne_top P (E₂ r))])
      exact ne_top_of_le_ne_top hsum_nn_ne hle_nn
    have hE_union_le : P.real E ≤ P.real E₁ + ∑' r : ℕ, P.real (E₂ r) := by
      have hPE_le : P.real E ≤ P.real (E \ NullCube) := by
        rw [Measure.real_def, Measure.real_def, measure_sdiff_null hNullCube]
      have hE_sub_le : P.real (E \ NullCube) ≤ P.real E₁ + P.real (⋃ r : ℕ, E₂ r) :=
        (measureReal_mono hcov_sub).trans (measureReal_union_le _ _)
      have hU_le : P.real (⋃ r : ℕ, E₂ r) ≤ ∑' r : ℕ, P.real (E₂ r) := by
        rw [Measure.real_def]
        have h1 : P (⋃ r : ℕ, E₂ r) ≤ ∑' r : ℕ, P (E₂ r) := measure_iUnion_le _
        have h2 : (P (⋃ r : ℕ, E₂ r)).toReal ≤ (∑' r : ℕ, P (E₂ r)).toReal :=
          ENNReal.toReal_mono hE₂_meas_ne_top h1
        refine h2.trans_eq ?_
        rw [ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top P _)]
        rfl
      linarith only [hPE_le, hE_sub_le, hU_le]
    have hsqrt2_le_u : Real.sqrt 2 ≤ u := by
      have h_half : (1 / 2 : ℝ) ≤ (n + 2 : ℝ) / (n + 3 : ℝ) := by
        rw [div_le_div_iff₀ zero_lt_two (by positivity)]
        nlinarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two h_half
    have hE₂_sum_le : ∑' r : ℕ, P.real (E₂ r) ≤ a * Real.exp (-b * phi) := by
      have h1 : ∑' r : ℕ, P.real (E₂ r) ≤ ∑' r : ℕ, 2 * Real.exp (-(u ^ (r + 2) * v)) :=
        hE₂_summ.tsum_le_tsum hE₂_le (hsumm_exp.mul_left 2)
      have h2 : ∑' r : ℕ, 2 * Real.exp (-(u ^ (r + 2) * v)) =
          2 * ∑' r : ℕ, Real.exp (-(u ^ (r + 2) * v)) := tsum_mul_left
      have h3 : 2 * ∑' r : ℕ, Real.exp (-(u ^ (r + 2) * v)) ≤
          (2 / (u * v * Real.log u)) * Real.exp (-(u * v)) := by
        calc 2 * ∑' r : ℕ, Real.exp (-(u ^ (r + 2) * v))
            ≤ 2 * ((1 / (u * v * Real.log u)) * Real.exp (-(u * v))) :=
              mul_le_mul_of_nonneg_left hsum_exp_le zero_le_two
          _ = (2 / (u * v * Real.log u)) * Real.exp (-(u * v)) := by ring
      have hlogu_ge : (1 / 2 : ℝ) * Real.log 2 ≤ Real.log u := by
        dsimp only [u]
        rw [Real.log_rpow two_pos]
        have h_half : (1 / 2 : ℝ) ≤ (n + 2 : ℝ) / (n + 3 : ℝ) := by
          rw [div_le_div_iff₀ zero_lt_two (by positivity)]
          nlinarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        exact mul_le_mul_of_nonneg_right h_half (by linarith only [Real.log_two_gt_d9])
      have hpref : 2 / (u * v * Real.log u) ≤ 1 := by
        have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hu_v_log : 2 ≤ u * v * Real.log u := by
          have hsq2 : 1.4 < Real.sqrt 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have h1 : 1.4 ≤ u := hsq2.le.trans hsqrt2_le_u
          have h2 : 0.346 ≤ Real.log u := by linarith only [hlog2, hlogu_ge]
          have huv_ge : 1.4 * 6 ≤ u * v :=
            mul_le_mul h1 hbig (by norm_num) (by linarith only [h1])
          calc (2 : ℝ) ≤ 1.4 * 6 * 0.346 := by norm_num
            _ ≤ (u * v) * Real.log u :=
                mul_le_mul huv_ge h2 (by norm_num) (by linarith only [huv_ge])
        exact div_le_one_of_le₀ hu_v_log (by positivity)
      have hexp_tail : Real.exp (-(u * v)) ≤ a * Real.exp (-b * phi) := by
        have h_uv : Real.sqrt 2 * v ≤ u * v :=
          mul_le_mul_of_nonneg_right hsqrt2_le_u hgap_pos.le
        have h_arg : -(u * v) ≤ G * (R + S₀) ^ (n ^ 2 + n) + (-b * phi) := by
          have hb1 : b * phi ≤ Real.sqrt 2 * C₂ * phi :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hphi_pos.le
          have hC3_1 : Real.sqrt 2 * C₃ ≤ G * (R + S₀) ^ (n ^ 2 + n) := by
            have h0 : 0 ≤ C₃ := hC₃_nn
            linarith only [h0, hC₃_le_G]
          have hv_eq : v = C₂ * phi - C₃ := rfl
          have h4 : Real.sqrt 2 * (C₂ * phi - C₃) ≤ u * v := hv_eq ▸ h_uv
          nlinarith only [h4, hb1, hC3_1]
        calc Real.exp (-(u * v))
            ≤ Real.exp (G * (R + S₀) ^ (n ^ 2 + n) + (-b * phi)) := Real.exp_le_exp.2 h_arg
          _ = a * Real.exp (-b * phi) := Real.exp_add _ _
      calc ∑' r : ℕ, P.real (E₂ r)
          ≤ 2 * ∑' r : ℕ, Real.exp (-(u ^ (r + 2) * v)) := h1.trans_eq h2
        _ ≤ (2 / (u * v * Real.log u)) * Real.exp (-(u * v)) := h3
        _ ≤ 1 * Real.exp (-(u * v)) :=
            mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
        _ = Real.exp (-(u * v)) := one_mul _
        _ ≤ a * Real.exp (-b * phi) := hexp_tail
    have hgoal_eq : -b * lambda ^ 2 / den = -b * phi := by dsimp only [phi]; ring
    rw [hgoal_eq]
    calc P.real E ≤ P.real E₁ + ∑' r : ℕ, P.real (E₂ r) := hE_union_le
      _ ≤ 2 * a * Real.exp (-b * phi) + a * Real.exp (-b * phi) := add_le_add hE₁_le hE₂_sum_le
      _ = 3 * a * Real.exp (-b * phi) := by ring

end Chaining

end Papers.arxiv_2102_08632

