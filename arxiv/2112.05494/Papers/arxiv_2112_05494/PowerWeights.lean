module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Ghosh, Ezequiel Rela, "Weighted
   Inequalities for Fractional maximal functions on the infinite rooted $k$-ary tree",
   arXiv:2112.05494v1, https://arxiv.org/abs/2112.05494v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05494.WeightExamples

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power Weights, Literal Parameter-Range Counterexample, and Repaired Examples on $\mathcal{T}^k$

This module formalizes Theorem 1.5 (`Thm-Ex`, `main.tex:220-224, 449-473`) of Ghosh--Rela
(`arXiv:2112.05494v1`), the counterexample to the literal published parameter range, the sharp
repaired parameter range, and concrete parameter examples for Theorems 1.3, 1.4, and 1.5:

1. **Power weights (`powerWeight`)**: `w(x) = (k : ℝ) ^ (β * |x|)` on `KaryTreeVertex k`.
2. **Literal Theorem 1.5 counterexample (`not_inWeightClass_powerWeight_literal`)**: at
   `(k, p, q, α, ε, β) = (2, 2, 6, 1 / 3, 1 / 2, 0)`, all hypotheses of the literal published
   statement (`0 < α < 1`, `1 < p < 1 / α`, `1 / q = 1 / p - α`, `0 ≤ β ≤ p * (p - 1) / q`,
   `ε = (1 - p * α) / (1 - α)`) hold, yet `w = powerWeight 2 0 = 1 ∉ \mathcal{Z}_{2,6}^{1/2,1/3}`
   (testing `E = karyLevel 2 r` and `F = {karyRoot 2}` gives `2^r ≤ C * 2^{5r/6}`, false for
   large `r`). The paper proof (`main.tex:469`) assumes `1 + 2 β q / p - p + δ ≥ 0`, which omits
   the lower bound `-p * δ / q ≤ β` (`δ < 0` when `α * p * (p + 1) > 1`).
3. **Repaired Theorem 1.5 (`powerWeight_isLevelScaleWeight`, `powerWeight_inWeightClass`,
   `powerWeight_sphericalFracMaximal_bound`, `powerWeight_fracMaximal_bound`)**: under
   `max 0 (-p * δ / q) ≤ β ≤ p - 1` (which generalizes `β ≤ p * (p - 1) / q` since `p < q`, and
   is sharp for `IsLevelScaleWeight`), `powerWeight k β` satisfies `IsLevelScaleWeight`, belongs
   to `InWeightClass k p q ((1 - p * α) / (1 - α)) α`, and gives weighted $L^p \to L^q$ bounds
   for $\mathcal{S}_\alpha$ and $M_\alpha$.
4. **Concrete parameter examples**: explicit non-degenerate instantiations at
   `(k, p, q, α, ε) = (2, 2, 3, 1 / 6, 4 / 5)` (`δ = 0`) for `β = 0` (`w ≡ 1`) and `β = 1 / 2`
   (`w(x) = 2^{|x|/2}`), and at `(k, p, q, α, ε) = (2, 2, 6, 1 / 3, 1 / 2)` (`δ = -3`) for
   `β = 1` (`w(x) = 2^{|x|}`).

## Main declarations

* `Papers.arxiv_2112_05494.powerWeight`: level-power weight `w(x) = (k : ℝ) ^ (β * |x|)`.
* `Papers.arxiv_2112_05494.not_inWeightClass_powerWeight_literal`: counterexample disproving the
  literal Theorem 1.5 range `0 ≤ β ≤ p * (p - 1) / q`.
* `Papers.arxiv_2112_05494.powerWeight_isLevelScaleWeight`,
  `Papers.arxiv_2112_05494.powerWeight_inWeightClass`,
  `Papers.arxiv_2112_05494.powerWeight_sphericalFracMaximal_bound`, and
  `Papers.arxiv_2112_05494.powerWeight_fracMaximal_bound`: repaired Theorem 1.5.

## Source correspondence

* `main.tex`:
  - Theorem 1.5 (`Thm-Ex`, `main.tex:220-224`, proof `main.tex:449-473`).
-/

public section

namespace Papers.arxiv_2112_05494

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Power Weights on $\mathcal{T}^k$ -/

/-- The level-power weight `w(x) = (k : ℝ) ^ (β * |x|)` on `KaryTreeVertex k`. -/
@[expose]
noncomputable def powerWeight (k : ℕ) (β : ℝ) (x : KaryTreeVertex k) : ℝ≥0 :=
  ⟨(k : ℝ) ^ (β * (x.1.length : ℝ)), Real.rpow_nonneg (Nat.cast_nonneg k) _⟩

lemma powerWeight_def (k : ℕ) (β : ℝ) (x : KaryTreeVertex k) :
    (powerWeight k β x : ℝ) = (k : ℝ) ^ (β * (x.1.length : ℝ)) := rfl

@[simp]
lemma powerWeight_zero_exp (k : ℕ) (x : KaryTreeVertex k) :
    powerWeight k 0 x = 1 := by
  ext
  simp [powerWeight_def]

@[simp]
lemma powerWeight_eq_on_karyLevel {k j : ℕ} (β : ℝ) {x : KaryTreeVertex k}
    (hx : x ∈ karyLevel k j) :
    (powerWeight k β x : ℝ) = (k : ℝ) ^ (β * (j : ℝ)) := by
  rw [powerWeight_def, mem_karyLevel_iff.mp hx]

private lemma weightedMeasure_powerWeight_const_le {k i j : ℕ}
    [MeasurableSpace (KaryTreeVertex k)] [DiscreteMeasurableSpace (KaryTreeVertex k)]
    (hk : 1 ≤ k) (β : ℝ) {x : KaryTreeVertex k} (hx : x ∈ karyLevel k j)
    (r m : ℕ) (hm_eq : i + 2 * m = j + r) (hmr : m ≤ r) :
    weightedMeasure k (powerWeight k β) (karyLevel k i ∩ karySphere k x r) ≤
      ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) - m) * (k : ℝ) ^ (β * (i : ℝ))) := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfin : (karyLevel k i ∩ karySphere k x r).Finite :=
    (finite_karyLevel k i).subset Set.inter_subset_left
  rw [weightedMeasure_finite_eq_sum (powerWeight k β) hfin]
  have hterm : ∀ y ∈ hfin.toFinset,
      ((powerWeight k β y : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) ^ (β * (i : ℝ))) := by
    intro y hy
    have hy_lvl : y ∈ karyLevel k i := (hfin.mem_toFinset.mp hy).1
    rw [← ENNReal.ofReal_coe_nnreal, powerWeight_eq_on_karyLevel β hy_lvl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin]
  have hcard : (karyLevel k i ∩ karySphere k x r).ncard ≤ k ^ (r - m) :=
    ncard_karyLevel_inter_karySphere_le hx hm_eq
  have hcard_enn : ((karyLevel k i ∩ karySphere k x r).ncard : ℝ≥0∞) ≤
      ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) - m)) := by
    have hnat : ((karyLevel k i ∩ karySphere k x r).ncard : ℝ≥0∞) ≤ (k : ℝ≥0∞) ^ (r - m) := by
      exact_mod_cast hcard
    refine hnat.trans_eq ?_
    have hk_eq : (k : ℝ≥0∞) ^ (r - m) = ENNReal.ofReal ((k : ℝ) ^ (r - m)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg k)]
    rw [hk_eq, ← Real.rpow_natCast (k : ℝ) (r - m), Nat.cast_sub hmr]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hk_pos.le _)]
  exact mul_le_mul_of_nonneg_right hcard_enn (by positivity)

/-! ### 2. Counterexample to Literal Theorem 1.5 (`Thm-Ex`, `main.tex:220-224`) -/

private lemma ncard_karyLevel_eq_pow {k r : ℕ} (hk : 1 ≤ k) :
    (karyLevel k r).ncard = k ^ r := by
  have heq : karyLevel k r = karySphere k (karyRoot k) r := by
    ext y
    rw [mem_karyLevel_iff, mem_karySphere_iff, dist_root_eq_length, eq_comm]
  rw [heq]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [karySphere_zero]
  · rw [ncard_karySphere_eq hk (karyRoot k) hr]
    have hlen : (karyRoot k).1.length = 0 := rfl
    have hnot : ¬ r ≤ 0 := by omega
    rw [hlen]
    simp only [hnot, ↓reduceIte, tsub_zero]
    have hpow_le : k ^ (r - 1) ≤ k ^ r := Nat.pow_le_pow_right hk (Nat.sub_le r 1)
    omega

/-- Counterexample showing that at `(k, p, q, α, ε, β) = (2, 2, 6, 1 / 3, 1 / 2, 0)`, the conditions
`0 < α < 1`, `1 < p < 1 / α`, `1 / q = 1 / p - α`, `0 ≤ β ≤ p * (p - 1) / q`, and
`ε = (1 - p * α) / (1 - α)` hold, yet `powerWeight 2 0` fails `InWeightClass 2 2 6 (1 / 2) (1 / 3)`
(testing `E = karyLevel 2 r` and `F = {karyRoot 2}` yields `2 ^ r ≤ C * 2 ^ (5 * r / 6)`). -/
theorem not_inWeightClass_powerWeight_literal :
    let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
    let α : ℝ := 1 / 3
    let p : ℝ := 2
    let q : ℝ := 6
    let β : ℝ := 0
    let ε : ℝ := (1 - p * α) / (1 - α)
    (0 < α ∧ α < 1 ∧ 1 < p ∧ p < 1 / α ∧ 1 / q = 1 / p - α ∧
      0 ≤ β ∧ β ≤ p * (p - 1) / q) ∧
      ¬ @InWeightClass 2 m p q ε α (powerWeight 2 β) := by
  intro m α p q β ε
  have hm : @DiscreteMeasurableSpace (KaryTreeVertex 2) m := ⟨fun _ ↦ trivial⟩
  refine ⟨⟨by norm_num [α], by norm_num [α], by norm_num [p], by norm_num [p, α],
    by norm_num [p, q, α], by norm_num [β], by norm_num [β, p, q]⟩, ?_⟩
  rintro ⟨-, -, C, hC, hW⟩
  have hk1 : 1 ≤ (2 : ℕ) := by decide
  have hε_val : ε * (1 - α) = 1 / 3 := by
    dsimp [ε, p, α]
    norm_num
  have hW_r : ∀ r : ℕ, 1 ≤ r → (2 : ℝ) ^ (r : ℝ) ≤ C * (2 : ℝ) ^ ((5 / 6 : ℝ) * r) := by
    intro r hr
    have hspec := hW r hr (karyLevel 2 r) {karyRoot 2}
    have hE_meas : weightedMeasure 2 (powerWeight 2 β) (karyLevel 2 r) = (2 : ℝ≥0∞) ^ r := by
      rw [weightedMeasure_finite_eq_sum _ (finite_karyLevel 2 r)]
      have hconst : ∀ x ∈ (finite_karyLevel 2 r).toFinset,
          ((powerWeight 2 β x : ℝ≥0) : ℝ≥0∞) = 1 := fun x _ ↦ by
        simp [β]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Set.ncard_eq_toFinset_card _ (finite_karyLevel 2 r), ncard_karyLevel_eq_pow hk1]
      simp
    have hF_meas : weightedMeasure 2 (powerWeight 2 β) {karyRoot 2} = 1 := by
      rw [weightedMeasure_singleton]
      simp [β]
    have hLHS_eq :
        ∑' x : ↑(karyLevel 2 r),
          weightedMeasure 2 (powerWeight 2 β) ({karyRoot 2} ∩ karySphere 2 x r) =
          (2 : ℝ≥0∞) ^ r := by
      have hterm : ∀ x : ↑(karyLevel 2 r),
          weightedMeasure 2 (powerWeight 2 β) ({karyRoot 2} ∩ karySphere 2 x r) = 1 := by
        intro x
        have hmem_root : karyRoot 2 ∈ karySphere 2 x.1 r := by
          rw [mem_karySphere_iff, SimpleGraph.dist_comm, dist_root_eq_length]
          exact mem_karyLevel_iff.mp x.2
        have hinter : {karyRoot 2} ∩ karySphere 2 x.1 r = {karyRoot 2} :=
          Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hmem_root)
        rw [hinter, hF_meas]
      simp_rw [hterm]
      calc ∑' _x : ↑(karyLevel 2 r), (1 : ℝ≥0∞)
          = ∑' x : KaryTreeVertex 2, (karyLevel 2 r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
            tsum_subtype (karyLevel 2 r) (fun _ ↦ (1 : ℝ≥0∞))
        _ = ∫⁻ x, (karyLevel 2 r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂Measure.count :=
            (lintegral_count _).symm
        _ = weightedMeasure 2 (powerWeight 2 β) (karyLevel 2 r) := by
            rw [weightedMeasure_apply, lintegral_indicator .of_discrete]
            simp [β]
        _ = (2 : ℝ≥0∞) ^ r := hE_meas
    rw [hLHS_eq, hE_meas, hF_meas, ENNReal.one_rpow, mul_one] at hspec
    have h2_ofReal : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    have hRHS_eq : ENNReal.ofReal C * ((2 : ℕ) : ℝ≥0∞) ^ (ε * r * (1 - α)) *
          ((2 : ℝ≥0∞) ^ r) ^ (1 / p) =
        ENNReal.ofReal (C * (2 : ℝ) ^ ((5 / 6 : ℝ) * r)) := by
      have h1 : ((2 : ℕ) : ℝ≥0∞) ^ (ε * (r : ℝ) * (1 - α)) =
          ENNReal.ofReal ((2 : ℝ) ^ ((1 / 3 : ℝ) * r)) := by
        have hexp : ε * (r : ℝ) * (1 - α) = (1 / 3 : ℝ) * r := by
          calc ε * (r : ℝ) * (1 - α) = (ε * (1 - α)) * r := by ring
            _ = (1 / 3 : ℝ) * r := by rw [hε_val]
        rw [Nat.cast_ofNat, hexp, h2_ofReal, ENNReal.ofReal_rpow_of_pos (by norm_num)]
      have h2 : ((2 : ℝ≥0∞) ^ r) ^ (1 / p) = ENNReal.ofReal ((2 : ℝ) ^ ((1 / 2 : ℝ) * r)) := by
        have hexp : (r : ℝ) * (1 / p) = (1 / 2 : ℝ) * r := by
          dsimp [p]; ring
        rw [← ENNReal.rpow_natCast (2 : ℝ≥0∞) r, ← ENNReal.rpow_mul, hexp,
          h2_ofReal, ENNReal.ofReal_rpow_of_pos (by norm_num)]
      rw [h1, h2, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hC.le, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hLHS_real : (2 : ℝ≥0∞) ^ r = ENNReal.ofReal ((2 : ℝ) ^ (r : ℝ)) := by
      rw [← ENNReal.rpow_natCast (2 : ℝ≥0∞) r, h2_ofReal, ENNReal.ofReal_rpow_of_pos (by norm_num)]
    rw [hRHS_eq, hLHS_real, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hspec
    exact hspec
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log C / Real.log ((2 : ℝ) ^ (1 / 6 : ℝ)))
  let r : ℕ := max 1 N
  have hr1 : 1 ≤ r := le_max_left 1 N
  have hrN : (N : ℝ) ≤ r := by exact_mod_cast le_max_right 1 N
  have hbound := hW_r r hr1
  have hbase_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 6 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (1 / 6 : ℝ)) := Real.log_pos hbase_gt1
  have hpow_gt : C < ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ (r : ℝ) := by
    have hlt_r : Real.log C / Real.log ((2 : ℝ) ^ (1 / 6 : ℝ)) < r := hN.trans_le hrN
    have hlt_mul : Real.log C < (r : ℝ) * Real.log ((2 : ℝ) ^ (1 / 6 : ℝ)) :=
      (div_lt_iff₀ hlog_pos).mp hlt_r
    rw [← Real.exp_log hC, Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_lt_exp.mpr (hlt_mul.trans_eq (mul_comm _ _))
  have hpow_split : (2 : ℝ) ^ (r : ℝ) = ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ (r : ℝ) *
      (2 : ℝ) ^ ((5 / 6 : ℝ) * r) := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hstrict : C * (2 : ℝ) ^ ((5 / 6 : ℝ) * r) < (2 : ℝ) ^ (r : ℝ) := by
    rw [hpow_split]
    exact mul_lt_mul_of_pos_right hpow_gt (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

/-! ### 3. Repaired Theorem 1.5 (`Thm-Ex`, `main.tex:220-224, 449-473`) -/

/-- Single-scale level condition for `powerWeight k β`: when `2 ≤ k`, `0 < α < 1`,
`1 < p < 1 / α`, `1 / q = 1 / p - α`, `0 ≤ β`, `-p * δ / q ≤ β` (where
`δ = (1 - α * p - α * p ^ 2) / (1 - α * p)`), and `β ≤ p - 1`, `powerWeight k β` satisfies
`IsLevelScaleWeight k p q α (powerWeight k β)`. -/
theorem powerWeight_isLevelScaleWeight {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α)
    (hβ0 : 0 ≤ β)
    (hβ_low : -p * ((1 - α * p - α * p ^ 2) / (1 - α * p)) / q ≤ β)
    (hβ_high : β ≤ p - 1) :
    IsLevelScaleWeight k p q α (powerWeight k β) := by
  have hk1 : 1 ≤ k := by omega
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hαp_lt1 : α * p < 1 := by
    rw [lt_div_iff₀ hα0] at hpα
    linarith
  have h1αp_pos : 0 < 1 - α * p := sub_pos.mpr hαp_lt1
  have hq_inv_pos : 0 < 1 / q := by
    rw [hpq, sub_pos, lt_div_iff₀ hp_pos]
    linarith
  have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
  have hp_lt_q : p < q := by
    have hinv : 1 / q < 1 / p := by linarith
    simpa using one_div_lt_one_div_of_lt hq_inv_pos hinv
  let δ : ℝ := (1 - α * p - α * p ^ 2) / (1 - α * p)
  refine ⟨1, one_pos, fun r i j hdiff x hx ↦ ?_⟩
  rw [one_mul]
  by_cases hne : (karyLevel k i ∩ karySphere k x r).Nonempty
  · rcases hne with ⟨y₀, hy₀_lvl, hy₀_sph⟩
    obtain ⟨m, hmr, hmj, hm_eq, -⟩ :=
      (dist_eq_iff_exists_confluent_depth hx hy₀_lvl).mp (mem_karySphere_iff.mp hy₀_sph)
    have hwm := weightedMeasure_powerWeight_const_le hk1 β hx r m hm_eq hmr
    have hw_pow : (powerWeight k β x : ℝ≥0∞) ^ (q / p) =
        ENNReal.ofReal ((k : ℝ) ^ ((j : ℝ) * β * q / p)) := by
      rw [← ENNReal.ofReal_coe_nnreal, powerWeight_eq_on_karyLevel β hx,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hk_pos.le _) (by positivity),
        ← Real.rpow_mul hk_pos.le]
      congr 2
      ring
    have hLHS_exp : ((k : ℝ) ^ ((r : ℝ) - m) * (k : ℝ) ^ (β * (i : ℝ))) =
        (k : ℝ) ^ (((r : ℝ) - m) + β * (i : ℝ) - (j : ℝ) * β * q / p) *
          (k : ℝ) ^ ((j : ℝ) * β * q / p) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
      congr 1
      ring
    have hRHS_exp :
        (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
          (k : ℝ) ^ ((j : ℝ) * β * q / p) =
        (k : ℝ) ^ (((r : ℝ) - m) * (p - δ) + (r : ℝ) * δ) *
          (k : ℝ) ^ ((j : ℝ) * β * q / p) := by
      have hij : (i : ℝ) + 2 * m = j + r := by exact_mod_cast hm_eq
      have hhalf : ((r : ℝ) + i - j) / 2 = (r : ℝ) - m := by linarith
      rw [hhalf, ← Real.rpow_add hk_pos]
    have hβ_coeff_nonpos : β - β * q / p ≤ 0 := by
      have h1_le_qp : 1 ≤ q / p := (one_le_div hp_pos).mpr hp_lt_q.le
      have hmul : β ≤ β * (q / p) := le_mul_of_one_le_right hβ0 h1_le_qp
      have hdiv : β * (q / p) = β * q / p := by ring
      linarith
    have hjm_nn : 0 ≤ (j : ℝ) - m := by
      have : (m : ℝ) ≤ j := by exact_mod_cast hmj
      linarith
    have hrm_nn : 0 ≤ (r : ℝ) - m := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hmr
      linarith
    have hdelta_nn : 0 ≤ δ + β * q / p := by
      have h1 : -p * δ ≤ β * q := (div_le_iff₀ hq_pos).mp hβ_low
      have h2 : -δ ≤ β * q / p := by
        rw [le_div_iff₀ hp_pos]
        linarith
      linarith
    have hdiff_id :
        (((r : ℝ) - m) + β * (i : ℝ) - (j : ℝ) * β * q / p) -
            (((r : ℝ) - m) * (p - δ) + (r : ℝ) * δ) =
          ((j : ℝ) - m) * (β - β * q / p) + ((r : ℝ) - m) * (1 + β - p) -
            (m : ℝ) * (δ + β * q / p) := by
      have hij : (i : ℝ) + 2 * m = j + r := by exact_mod_cast hm_eq
      have hi_eq : (i : ℝ) = (j : ℝ) + r - 2 * m := by linarith
      rw [hi_eq]
      ring
    have hterm1 : ((j : ℝ) - m) * (β - β * q / p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hjm_nn hβ_coeff_nonpos
    have hterm2 : ((r : ℝ) - m) * (1 + β - p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hrm_nn (by linarith)
    have hterm3 : 0 ≤ (m : ℝ) * (δ + β * q / p) :=
      mul_nonneg (Nat.cast_nonneg m) hdelta_nn
    have hexp_le :
        ((r : ℝ) - m) + β * (i : ℝ) - (j : ℝ) * β * q / p ≤
          ((r : ℝ) - m) * (p - δ) + (r : ℝ) * δ := by
      linarith
    have hk_le : (k : ℝ) ^ ((r : ℝ) - m) * (k : ℝ) ^ (β * (i : ℝ)) ≤
        (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
          (k : ℝ) ^ ((j : ℝ) * β * q / p) := by
      rw [hLHS_exp, hRHS_exp]
      refine mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le) (by positivity)
    rw [hw_pow, ← ENNReal.ofReal_mul (by positivity)]
    exact hwm.trans (ENNReal.ofReal_le_ofReal hk_le)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact _root_.zero_le

/-- One-weight membership for `powerWeight k β`: when `2 ≤ k`, `0 < α < 1`, `1 < p < 1 / α`,
`1 / q = 1 / p - α`, `0 ≤ β`, `-p * δ / q ≤ β` (where `δ = (1 - α p - α p^2) / (1 - α p)`), and
`β ≤ p - 1`, `powerWeight k β ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}` with
`ε = (1 - p * α) / (1 - α)`. -/
theorem powerWeight_inWeightClass {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α)
    (hβ0 : 0 ≤ β)
    (hβ_low : -p * ((1 - α * p - α * p ^ 2) / (1 - α * p)) / q ≤ β)
    (hβ_high : β ≤ p - 1) :
    InWeightClass k p q ((1 - p * α) / (1 - α)) α (powerWeight k β) :=
  inWeightClass_of_levelScale_cond hk hα0 hα1 hp1 hpα hpq
    (powerWeight_isLevelScaleWeight hk hα0 hα1 hp1 hpα hpq hβ0 hβ_low hβ_high)

/-- Boundedness of $\mathcal{S}_\alpha$ for `powerWeight k β`: when `2 ≤ k`, `0 < α < 1`,
`1 < p < 1 / α`, `1 / q = 1 / p - α`, `0 ≤ β`, `-p * δ / q ≤ β`, and `β ≤ p - 1`,
$\mathcal{S}_\alpha : L^p(w) \to L^q(w)$ boundedly. -/
theorem powerWeight_sphericalFracMaximal_bound {k : ℕ}
    [MeasurableSpace (KaryTreeVertex k)] [DiscreteMeasurableSpace (KaryTreeVertex k)]
    (hk : 2 ≤ k) {p q α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α) (hβ0 : 0 ≤ β)
    (hβ_low : -p * ((1 - α * p - α * p ^ 2) / (1 - α * p)) / q ≤ β)
    (hβ_high : β ≤ p - 1) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k (powerWeight k β)) q (sphericalFracMaximal k α f) ≤
        ENNReal.ofReal C *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k (powerWeight k β)) :=
  sphericalFracMaximal_bound_of_levelScale_cond hk hα0 hα1 hp1 hpα hpq
    (powerWeight_isLevelScaleWeight hk hα0 hα1 hp1 hpα hpq hβ0 hβ_low hβ_high)

/-- Boundedness of $M_\alpha$ for `powerWeight k β`: when `2 ≤ k`, `0 < α < 1`, `1 < p < 1 / α`,
`1 / q = 1 / p - α`, `0 ≤ β`, `-p * δ / q ≤ β`, and `β ≤ p - 1`,
$M_\alpha : L^p(w) \to L^q(w)$ boundedly. -/
theorem powerWeight_fracMaximal_bound {k : ℕ}
    [MeasurableSpace (KaryTreeVertex k)] [DiscreteMeasurableSpace (KaryTreeVertex k)]
    (hk : 2 ≤ k) {p q α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α) (hβ0 : 0 ≤ β)
    (hβ_low : -p * ((1 - α * p - α * p ^ 2) / (1 - α * p)) / q ≤ β)
    (hβ_high : β ≤ p - 1) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k (powerWeight k β)) q (fracMaximal k α f) ≤
        ENNReal.ofReal C *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k (powerWeight k β)) :=
  fracMaximal_bound_of_levelScale_cond hk hα0 hα1 hp1 hpα hpq
    (powerWeight_isLevelScaleWeight hk hα0 hα1 hp1 hpα hpq hβ0 hβ_low hβ_high)

/-! ### 4. Concrete Parameter Examples -/

/-- Explicit example for weight membership and $L^2 \to L^3$ boundedness of
`S_{1/6}` at `(k, p, q, α, ε) = (2, 2, 3, 1 / 6, 4 / 5)` (`δ = 0`) with `powerWeight 2 0`. -/
theorem powerWeight_const_witness :
    let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
    @InWeightClass 2 m 2 3 (4 / 5) (1 / 6) (powerWeight 2 0) ∧
      ∃ C > 0, ∀ f : KaryTreeVertex 2 → ℝ,
        @lpNorm (KaryTreeVertex 2) m (@weightedMeasure 2 m (powerWeight 2 0)) 3
            (sphericalFracMaximal 2 (1 / 6) f) ≤
          ENNReal.ofReal C *
            eLpNorm f (ENNReal.ofReal 2) (@weightedMeasure 2 m (powerWeight 2 0)) := by
  let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
  have hm : @DiscreteMeasurableSpace (KaryTreeVertex 2) m := ⟨fun _ ↦ trivial⟩
  have hε : ((1 - (2 : ℝ) * (1 / 6)) / (1 - (1 / 6))) = 4 / 5 := by norm_num
  have hW := @powerWeight_inWeightClass 2 m hm (by decide)
    2 3 (1 / 6) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hε] at hW
  exact ⟨hW, @sphericalFracMaximal_bound 2 m hm (by decide) 2 3 (4 / 5) (1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (powerWeight 2 0) hW⟩

/-- Explicit non-constant weight example for weight membership and $L^2 \to L^3$
boundedness of `S_{1/6}` at `(k, p, q, α, ε) = (2, 2, 3, 1 / 6, 4 / 5)` (`δ = 0`) with
`powerWeight 2 (1 / 2)` (`w(x) = 2 ^ (|x| / 2)`). -/
theorem powerWeight_nonconst_witness :
    let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
    @InWeightClass 2 m 2 3 (4 / 5) (1 / 6) (powerWeight 2 (1 / 2)) ∧
      ∃ C > 0, ∀ f : KaryTreeVertex 2 → ℝ,
        @lpNorm (KaryTreeVertex 2) m (@weightedMeasure 2 m (powerWeight 2 (1 / 2))) 3
            (sphericalFracMaximal 2 (1 / 6) f) ≤
          ENNReal.ofReal C *
            eLpNorm f (ENNReal.ofReal 2) (@weightedMeasure 2 m (powerWeight 2 (1 / 2))) := by
  let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
  have hm : @DiscreteMeasurableSpace (KaryTreeVertex 2) m := ⟨fun _ ↦ trivial⟩
  have hε : ((1 - (2 : ℝ) * (1 / 6)) / (1 - (1 / 6))) = 4 / 5 := by norm_num
  have hW := @powerWeight_inWeightClass 2 m hm (by decide)
    2 3 (1 / 6) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hε] at hW
  exact ⟨hW, @sphericalFracMaximal_bound 2 m hm (by decide) 2 3 (4 / 5) (1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (powerWeight 2 (1 / 2)) hW⟩

/-- Concrete boundary-endpoint witness in the `δ < 0` regime at
`(k, p, q, α, ε, β) = (2, 2, 6, 1 / 3, 1 / 2, 1)` (`δ = -3`, `-p * δ / q = 1 = p - 1`), showing
that `w(x) = 2 ^ |x|` belongs to `\mathcal{Z}_{2,6}^{1/2,1/3}` and makes `S_{1/3} : L^2(w) → L^6(w)`
bounded even though `β = 0` fails at the same `(k, p, q, α)`. -/
theorem powerWeight_negDelta_witness :
    let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
    @InWeightClass 2 m 2 6 (1 / 2) (1 / 3) (powerWeight 2 1) ∧
      ∃ C > 0, ∀ f : KaryTreeVertex 2 → ℝ,
        @lpNorm (KaryTreeVertex 2) m (@weightedMeasure 2 m (powerWeight 2 1)) 6
            (sphericalFracMaximal 2 (1 / 3) f) ≤
          ENNReal.ofReal C *
            eLpNorm f (ENNReal.ofReal 2) (@weightedMeasure 2 m (powerWeight 2 1)) := by
  let m : MeasurableSpace (KaryTreeVertex 2) := ⊤
  have hm : @DiscreteMeasurableSpace (KaryTreeVertex 2) m := ⟨fun _ ↦ trivial⟩
  have hε : ((1 - (2 : ℝ) * (1 / 3)) / (1 - (1 / 3))) = 1 / 2 := by norm_num
  have hW := @powerWeight_inWeightClass 2 m hm (by decide)
    2 6 (1 / 3) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hε] at hW
  exact ⟨hW, @sphericalFracMaximal_bound 2 m hm (by decide) 2 6 (1 / 2) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (powerWeight 2 1) hW⟩

end Papers.arxiv_2112_05494
