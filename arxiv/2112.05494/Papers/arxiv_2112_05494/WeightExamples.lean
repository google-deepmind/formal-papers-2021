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

public import Papers.arxiv_2112_05494.WeightedBounds

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Single-Scale Weight Criterion on $\mathcal{T}^k$

This module formalizes the single-scale weight criterion (Theorem 1.4, `Example-Thm`) in
Section 3 (Examples, `main.tex:367`) of Ghosh--Rela (`arXiv:2112.05494v1`). On the
Hardy--Littlewood--Sobolev line `1 / q = 1 / p - α` (`0 < α < 1`, `1 < p < 1 / α`), the
single-scale level condition (`cond-weight-1`) implies `w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}`
with `ε = (1 - p * α) / (1 - α)`, yielding boundedness of `S_α` and `M_α` on `L^p(w) → L^q(w)`.
Concrete power-weight examples (`Thm-Ex`) and the literal parameter-range counterexample live in
`Papers.arxiv_2112_05494.PowerWeights`.

## Main declarations

* `Papers.arxiv_2112_05494.IsLevelScaleWeight`: single-scale condition (`cond-weight-1`).
* `Papers.arxiv_2112_05494.inWeightClass_of_levelScale_cond`,
  `Papers.arxiv_2112_05494.sphericalFracMaximal_bound_of_levelScale_cond`, and
  `Papers.arxiv_2112_05494.fracMaximal_bound_of_levelScale_cond`: Theorem 1.4 and its
  $L^p(w) \to L^q(w)$ boundedness corollaries for $\mathcal{S}_\alpha$ and $M_\alpha$.

## Source correspondence

* `main.tex`:
  - Theorem 1.4 (`Example-Thm`, `main.tex:210-218`, proof `main.tex:370-447`).
-/

public section

namespace Papers.arxiv_2112_05494

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Single-Scale Weight Condition and Theorem 1.4 (`Example-Thm`) -/

/-- The single-scale level weight condition on $\mathcal{T}^k$:
for all `r, i, j : ℕ` with `|(i : ℤ) - j| ≤ r` and all `x ∈ karyLevel k j`,
`w(T_i ∩ S(x, r)) ≤ C₀ * k^{((r + i - j) / 2) * (p - δ)} * k^{r * δ} * w(x)^{q / p}`,
where `δ = (1 - α * p - α * p ^ 2) / (1 - α * p)`. -/
@[expose]
def IsLevelScaleWeight (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (p q α : ℝ) (w : KaryTreeVertex k → ℝ≥0) : Prop :=
  let δ : ℝ := (1 - α * p - α * p ^ 2) / (1 - α * p)
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (r i j : ℕ), |(i : ℤ) - j| ≤ r → ∀ x ∈ karyLevel k j,
    weightedMeasure k w (karyLevel k i ∩ karySphere k x r) ≤
      ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
        (k : ℝ) ^ ((r : ℝ) * δ)) * (w x : ℝ≥0∞) ^ (q / p)

lemma isLevelScaleWeight_def (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (p q α : ℝ) (w : KaryTreeVertex k → ℝ≥0) :
    IsLevelScaleWeight k p q α w ↔
      let δ : ℝ := (1 - α * p - α * p ^ 2) / (1 - α * p)
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (r i j : ℕ), |(i : ℤ) - j| ≤ r → ∀ x ∈ karyLevel k j,
        weightedMeasure k w (karyLevel k i ∩ karySphere k x r) ≤
          ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
            (k : ℝ) ^ ((r : ℝ) * δ)) * (w x : ℝ≥0∞) ^ (q / p) := Iff.rfl

private lemma finset_sum_rpow_le_of_le {R B : ℝ} (hR : 1 < R) (S : Finset ℕ)
    (hS : ∀ i ∈ S, (i : ℝ) ≤ B) :
    ∑ i ∈ S, R ^ (i : ℝ) ≤ (R / (R - 1)) * R ^ B := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hRsub : 0 < R - 1 := sub_pos.mpr hR
  by_cases hSne : S.Nonempty
  · let M := S.max' hSne
    have hM_mem : M ∈ S := S.max'_mem hSne
    have hMB : (M : ℝ) ≤ B := hS M hM_mem
    have hsub : S ⊆ Finset.range (M + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S i hi))
    have hsum1 : ∑ i ∈ S, R ^ (i : ℝ) ≤ ∑ i ∈ Finset.range (M + 1), R ^ i := by
      calc ∑ i ∈ S, R ^ (i : ℝ)
          = ∑ i ∈ S, R ^ i := Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast R i
        _ ≤ ∑ i ∈ Finset.range (M + 1), R ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    rw [geom_sum_eq hR.ne'] at hsum1
    have hgeom : (R ^ (M + 1) - 1) / (R - 1) ≤ (R / (R - 1)) * R ^ (M : ℝ) := by
      have h1 : R ^ (M + 1) - 1 ≤ R ^ (M + 1) := by linarith
      calc (R ^ (M + 1) - 1) / (R - 1)
          ≤ R ^ (M + 1) / (R - 1) := div_le_div_of_nonneg_right h1 hRsub.le
        _ = (R / (R - 1)) * R ^ (M : ℝ) := by
            rw [pow_succ', Real.rpow_natCast]; ring
    have hrpow_le : R ^ (M : ℝ) ≤ R ^ B := Real.rpow_le_rpow_of_exponent_le hR.le hMB
    calc ∑ i ∈ S, R ^ (i : ℝ)
        ≤ (R ^ (M + 1) - 1) / (R - 1) := hsum1
      _ ≤ (R / (R - 1)) * R ^ (M : ℝ) := hgeom
      _ ≤ (R / (R - 1)) * R ^ B := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    positivity

private lemma tsum_rpow_le_rpow_tsum_real {α : Type*} {r : ℝ} (hr : 1 ≤ r) (f : α → ℝ≥0∞) :
    ∑' x : α, (f x) ^ r ≤ (∑' x : α, f x) ^ r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hfin : ∀ s : Finset α, ∑ x ∈ s, (f x) ^ r ≤ (∑ x ∈ s, f x) ^ r := by
    intro s
    by_cases hsum0 : ∑ x ∈ s, f x = 0
    · have hf0 : ∀ x ∈ s, f x = 0 := fun x hx ↦ by
        have hle : f x ≤ ∑ y ∈ s, f y := Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) hx
        rw [hsum0] at hle
        exact le_antisymm hle _root_.zero_le
      rw [hsum0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
      exact le_of_eq (Finset.sum_eq_zero fun x hx ↦ by
        rw [hf0 x hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)])
    by_cases hsum_top : ∑ x ∈ s, f x = ⊤
    · rw [hsum_top, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hr)]
      exact le_top
    have hsum_pos : 0 < ∑ x ∈ s, f x := pos_iff_ne_zero.mpr hsum0
    have hle1 : ∀ x ∈ s, f x / (∑ y ∈ s, f y) ≤ 1 := fun x hx ↦
      ENNReal.div_le_of_le_mul (by
        rw [one_mul]
        exact Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) hx)
    have hpow_le : ∀ x ∈ s, (f x / (∑ y ∈ s, f y)) ^ r ≤ f x / (∑ y ∈ s, f y) := fun x hx ↦
      ENNReal.rpow_le_self_of_le_one (hle1 x hx) hr
    have hsum_div : ∑ x ∈ s, (f x / (∑ y ∈ s, f y)) ^ r ≤
        ∑ x ∈ s, f x / (∑ y ∈ s, f y) := Finset.sum_le_sum hpow_le
    have hsum_eq_one : ∑ x ∈ s, f x / (∑ y ∈ s, f y) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ENNReal.mul_inv_cancel hsum0 hsum_top]
    rw [hsum_eq_one] at hsum_div
    have hpow_eq : ∑ x ∈ s, (f x / (∑ y ∈ s, f y)) ^ r =
        (∑ x ∈ s, (f x) ^ r) / (∑ y ∈ s, f y) ^ r := by
      simp_rw [ENNReal.div_rpow_of_nonneg _ _ hr0, div_eq_mul_inv, Finset.sum_mul]
    rw [hpow_eq, ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.rpow_pos hsum_pos hsum_top).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hr0 hsum_top)), one_mul] at hsum_div
    exact hsum_div
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (hfin s).trans (ENNReal.rpow_le_rpow (sum_le_tsum s) hr0)

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (htop : ∑' n, ENNReal.ofReal (f n) ≠ ⊤) : Summable f := by
  let g : ℕ → ℝ≥0 := fun n ↦ ⟨f n, hf n⟩
  have hcoe : (fun n ↦ (g n : ℝ≥0∞)) = fun n ↦ ENNReal.ofReal (f n) := by
    ext n; exact (ENNReal.ofReal_eq_coe_nnreal (hf n)).symm
  rw [← hcoe, ENNReal.tsum_coe_ne_top_iff_summable] at htop
  exact NNReal.summable_coe.mpr htop

private lemma weightedMeasure_union_karyLevel {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    (E : Set (KaryTreeVertex k)) :
    weightedMeasure k w E = ∑' j : ℕ, weightedMeasure k w (E ∩ karyLevel k j) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ E ∩ karyLevel k j) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij ((mem_karyLevel_iff.mp hxi.2).symm.trans (mem_karyLevel_iff.mp hxj.2))
  have hunion : E = ⋃ j : ℕ, E ∩ karyLevel k j := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_karyLevel_iff]
    exact ⟨fun hx ↦ ⟨x.1.length, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hunion]
  exact measure_iUnion hdisj (fun _ ↦ .of_discrete)

/-- Single-scale level criterion: if `2 ≤ k`, `1 / q = 1 / p - α` with `0 < α < 1` and
`1 < p < 1 / α`, and `w` satisfies `IsLevelScaleWeight k p q α w`, then
`w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}` for `ε = (1 - p * α) / (1 - α)`. -/
theorem inWeightClass_of_levelScale_cond {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α) {w : KaryTreeVertex k → ℝ≥0}
    (hw : IsLevelScaleWeight k p q α w) :
    InWeightClass k p q ((1 - p * α) / (1 - α)) α w := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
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
  have hq_gt1 : 1 < q := hp1.trans hp_lt_q
  have hqp : 1 ≤ q / p := (one_le_div hp_pos).mpr hp_lt_q.le
  have h1q_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq_pos).mpr hq_gt1.le)
  have h1q_pos : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq_pos).mpr hq_gt1)
  have hε0 : 0 < (1 - p * α) / (1 - α) := div_pos (by linarith) h1α_pos
  have hε1 : (1 - p * α) / (1 - α) < 1 := by
    rw [div_lt_one h1α_pos]
    nlinarith
  let δ : ℝ := (1 - α * p - α * p ^ 2) / (1 - α * p)
  have hpδ_pos : 0 < p - δ := by
    have heq : p - δ = (p - 1 + α * p) / (1 - α * p) := by
      rw [eq_div_iff h1αp_pos.ne']
      dsimp [δ]
      rw [sub_mul, div_mul_cancel₀ _ h1αp_pos.ne']
      ring
    rw [heq]
    exact div_pos (by nlinarith) h1αp_pos
  have hp1δ_pos : 0 < p + 1 - δ := by linarith
  rcases hw with ⟨C₀, hC₀_pos, hW⟩
  let C_geom1 : ℝ := (k : ℝ) ^ ((p - δ) / 2) / ((k : ℝ) ^ ((p - δ) / 2) - 1)
  let C_geom2 : ℝ := (k : ℝ) ^ (1 / 2 : ℝ) / ((k : ℝ) ^ (1 / 2 : ℝ) - 1)
  have hk_rpow_pδ : 1 < (k : ℝ) ^ ((p - δ) / 2) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hk_rpow_half : 1 < (k : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hCg1_pos : 0 < C_geom1 := div_pos (by positivity) (sub_pos.mpr hk_rpow_pδ)
  have hCg2_pos : 0 < C_geom2 := div_pos (by positivity) (sub_pos.mpr hk_rpow_half)
  let C_scale : ℝ := max C₀ 1
  have hC_scale_pos : 0 < C_scale := by positivity
  let C_tot : ℝ := C_scale * (C_geom1 + C_geom2)
  have hC_tot_pos : 0 < C_tot := mul_pos hC_scale_pos (add_pos hCg1_pos hCg2_pos)
  refine ⟨hε0, hε1, C_tot, hC_tot_pos, fun r hr E F ↦ ?_⟩
  have hε_exp : (1 - p * α) / (1 - α) * (r : ℝ) * (1 - α) = (r : ℝ) * (1 - p * α) := by
    field_simp [h1α_pos.ne']
  have hk_eps_eq : (k : ℝ≥0∞) ^ ((1 - p * α) / (1 - α) * (r : ℝ) * (1 - α)) =
      ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * (1 - p * α))) := by
    rw [hε_exp, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hk_pos]
  by_cases hwE0 : weightedMeasure k w E = 0
  · have hwE_pt : ∀ x ∈ E, w x = 0 := by
      intro x hx
      have hle : (w x : ℝ≥0∞) ≤ weightedMeasure k w E := by
        rw [← weightedMeasure_singleton w x]
        exact measure_mono (Set.singleton_subset_iff.mpr hx)
      rw [hwE0] at hle
      exact_mod_cast nonpos_iff_eq_zero.mp hle
    have hLHS0 : ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) = 0 := by
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      have hx_w : w x.1 = 0 := hwE_pt x.1 x.2
      let j : ℕ := x.1.1.length
      have hxj : x.1 ∈ karyLevel k j := rfl
      have hS_sub : F ∩ karySphere k x.1 r ⊆
          ⋃ m ∈ Finset.range (min r j + 1),
            karyLevel k ((j - m) + (r - m)) ∩ karySphere k x.1 r := by
        intro y hy
        have hy_lvl : y ∈ karyLevel k y.1.length := rfl
        obtain ⟨m, hmr, hmj, hm_eq, -⟩ :=
          (dist_eq_iff_exists_confluent_depth hxj hy_lvl).mp (mem_karySphere_iff.mp hy.2)
        refine Set.mem_iUnion₂.mpr
          ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_, hy.2⟩
        rw [mem_karyLevel_iff]
        omega
      have hzero_term : ∀ m ∈ Finset.range (min r j + 1),
          weightedMeasure k w (karyLevel k ((j - m) + (r - m)) ∩ karySphere k x.1 r) = 0 := by
        intro m hm
        have hm_le : m ≤ min r j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hdiff : |(((j - m) + (r - m) : ℕ) : ℤ) - j| ≤ r := by
          rw [abs_le]
          omega
        have hWm := hW r ((j - m) + (r - m)) j hdiff x.1 hxj
        rw [hx_w, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (div_pos hq_pos hp_pos), mul_zero]
          at hWm
        exact nonpos_iff_eq_zero.mp hWm
      have hmono : weightedMeasure k w (F ∩ karySphere k x.1 r) ≤
          ∑ m ∈ Finset.range (min r j + 1),
            weightedMeasure k w (karyLevel k ((j - m) + (r - m)) ∩ karySphere k x.1 r) :=
        (measure_mono hS_sub).trans (measure_biUnion_finset_le _ _)
      rw [Finset.sum_eq_zero hzero_term] at hmono
      exact nonpos_iff_eq_zero.mp hmono
    rw [hLHS0]
    exact _root_.zero_le
  by_cases hwF0 : weightedMeasure k w F = 0
  · have hLHS0 : ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) = 0 :=
      tsum_eq_zero_iff.mpr fun x ↦
        nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans hwF0.le)
    rw [hLHS0]
    exact _root_.zero_le
  by_cases hEt : weightedMeasure k w E = ⊤
  · have hC_ne0 : ENNReal.ofReal C_tot ≠ 0 := (ENNReal.ofReal_pos.mpr hC_tot_pos).ne'
    have hkeps_ne0 : (k : ℝ≥0∞) ^ ((1 - p * α) / (1 - α) * (r : ℝ) * (1 - α)) ≠ 0 := by
      rw [hk_eps_eq]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hk_pos _)).ne'
    have hE_top : weightedMeasure k w E ^ (1 / p) = ⊤ := by
      rw [hEt, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)]
    by_cases hFt : weightedMeasure k w F = ⊤
    · have hF_top : weightedMeasure k w F ^ (1 - 1 / q) = ⊤ := by
        rw [hFt, ENNReal.top_rpow_of_pos h1q_pos]
      rw [hE_top, hF_top, ENNReal.mul_top (mul_ne_zero hC_ne0 hkeps_ne0),
        ENNReal.top_mul ENNReal.top_ne_zero]
      exact le_top
    · have hF_ne0 : weightedMeasure k w F ^ (1 - 1 / q) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hwF0) hFt).ne'
      rw [hE_top, ENNReal.mul_top (mul_ne_zero hC_ne0 hkeps_ne0), ENNReal.top_mul hF_ne0]
      exact le_top
  by_cases hFt : weightedMeasure k w F = ⊤
  · have hC_ne0 : ENNReal.ofReal C_tot ≠ 0 := (ENNReal.ofReal_pos.mpr hC_tot_pos).ne'
    have hkeps_ne0 : (k : ℝ≥0∞) ^ ((1 - p * α) / (1 - α) * (r : ℝ) * (1 - α)) ≠ 0 := by
      rw [hk_eps_eq]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hk_pos _)).ne'
    have hE_ne0 : weightedMeasure k w E ^ (1 / p) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hwE0) hEt).ne'
    have hF_top : weightedMeasure k w F ^ (1 - 1 / q) = ⊤ := by
      rw [hFt, ENNReal.top_rpow_of_pos h1q_pos]
    rw [hF_top, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hC_ne0 hkeps_ne0) hE_ne0)]
    exact le_top
  have htop : weightedMeasure k w E ≠ ⊤ ∧ weightedMeasure k w F ≠ ⊤ := ⟨hEt, hFt⟩
  have hwE_lt_top : weightedMeasure k w E < ⊤ := lt_top_iff_ne_top.mpr htop.1
  have hwF_lt_top : weightedMeasure k w F < ⊤ := lt_top_iff_ne_top.mpr htop.2
  have hwE_pos : 0 < (weightedMeasure k w E).toReal :=
    ENNReal.toReal_pos hwE0 htop.1
  have hwF_pos : 0 < (weightedMeasure k w F).toReal :=
    ENNReal.toReal_pos hwF0 htop.2
  let E_j : ℕ → Set (KaryTreeVertex k) := fun j ↦ E ∩ karyLevel k j
  let F_i : ℕ → Set (KaryTreeVertex k) := fun i ↦ F ∩ karyLevel k i
  have hEj_fin : ∀ j : ℕ, (E_j j).Finite := fun j ↦
    (finite_karyLevel k j).subset Set.inter_subset_right
  have hFi_fin : ∀ i : ℕ, (F_i i).Finite := fun i ↦
    (finite_karyLevel k i).subset Set.inter_subset_right
  have hEj_lt_top : ∀ j : ℕ, weightedMeasure k w (E_j j) < ⊤ := fun j ↦
    weightedMeasure_finite_lt_top w (hEj_fin j)
  have hFi_lt_top : ∀ i : ℕ, weightedMeasure k w (F_i i) < ⊤ := fun i ↦
    weightedMeasure_finite_lt_top w (hFi_fin i)
  have hwE_sum : ∑' j : ℕ, weightedMeasure k w (E_j j) = weightedMeasure k w E :=
    (weightedMeasure_union_karyLevel w E).symm
  have hwF_sum : ∑' i : ℕ, weightedMeasure k w (F_i i) = weightedMeasure k w F :=
    (weightedMeasure_union_karyLevel w F).symm
  let A : ℕ → ℝ := fun j ↦ (weightedMeasure k w (E_j j)).toReal ^ (q / p) / (k : ℝ) ^ ((p - δ) * j)
  let B : ℕ → ℝ := fun i ↦ (weightedMeasure k w (F_i i)).toReal / (k : ℝ) ^ i
  have hA_nn : ∀ j : ℕ, 0 ≤ A j := fun j ↦ by
    dsimp [A]
    exact div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hk_pos.le _)
  have hB_nn : ∀ i : ℕ, 0 ≤ B i := fun i ↦ by
    dsimp [B]
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hk_pos.le _)
  have hAsum : Summable (fun j : ℕ ↦ (k : ℝ) ^ ((p - δ) * j) * A j) ∧
      ∑' j : ℕ, (k : ℝ) ^ ((p - δ) * j) * A j ≤ (weightedMeasure k w E).toReal ^ (q / p) := by
    have hterm_eq : ∀ j : ℕ, (k : ℝ) ^ ((p - δ) * j) * A j =
        (weightedMeasure k w (E_j j)).toReal ^ (q / p) := fun j ↦ by
      dsimp [A]
      have hkne : (k : ℝ) ^ ((p - δ) * j) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      field_simp [hkne]
    simp_rw [hterm_eq]
    have h_enn : ∑' j : ℕ, weightedMeasure k w (E_j j) ^ (q / p) ≤
        weightedMeasure k w E ^ (q / p) := by
      calc ∑' j : ℕ, weightedMeasure k w (E_j j) ^ (q / p)
          ≤ (∑' j : ℕ, weightedMeasure k w (E_j j)) ^ (q / p) :=
            tsum_rpow_le_rpow_tsum_real hqp _
        _ = weightedMeasure k w E ^ (q / p) := by rw [hwE_sum]
    have h_toReal_eq : ∀ j : ℕ, ENNReal.ofReal ((weightedMeasure k w (E_j j)).toReal ^ (q / p)) =
        weightedMeasure k w (E_j j) ^ (q / p) := fun j ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal (hEj_lt_top j).ne]
    have h_E_eq : weightedMeasure k w E ^ (q / p) =
        ENNReal.ofReal ((weightedMeasure k w E).toReal ^ (q / p)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal htop.1]
    have hsumm_enn :
        ∑' j : ℕ, ENNReal.ofReal ((weightedMeasure k w (E_j j)).toReal ^ (q / p)) < ⊤ := by
      have hle : ∑' j : ℕ, ENNReal.ofReal ((weightedMeasure k w (E_j j)).toReal ^ (q / p)) ≤
          weightedMeasure k w E ^ (q / p) := by
        simpa only [h_toReal_eq] using h_enn
      exact hle.trans_lt (by rw [h_E_eq]; exact ENNReal.ofReal_lt_top)
    have hsumm : Summable (fun j : ℕ ↦ (weightedMeasure k w (E_j j)).toReal ^ (q / p)) :=
      summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity) hsumm_enn.ne
    have hle_real : ∑' j : ℕ, (weightedMeasure k w (E_j j)).toReal ^ (q / p) ≤
        (weightedMeasure k w E).toReal ^ (q / p) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      simpa only [h_toReal_eq, h_E_eq] using h_enn
    exact ⟨hsumm, hle_real⟩
  have hBsum : Summable (fun i : ℕ ↦ (k : ℝ) ^ i * B i) ∧
      ∑' i : ℕ, (k : ℝ) ^ i * B i = (weightedMeasure k w F).toReal := by
    have hterm_eq : ∀ i : ℕ, (k : ℝ) ^ i * B i = (weightedMeasure k w (F_i i)).toReal := fun i ↦ by
      dsimp [B]
      have hkne : (k : ℝ) ^ i ≠ 0 := pow_ne_zero i hk_pos.ne'
      field_simp [hkne]
    simp_rw [hterm_eq]
    have h_toReal_eq : ∀ i : ℕ, ENNReal.ofReal (weightedMeasure k w (F_i i)).toReal =
        weightedMeasure k w (F_i i) := fun i ↦ ENNReal.ofReal_toReal (hFi_lt_top i).ne
    have hsumm_enn : ∑' i : ℕ, ENNReal.ofReal (weightedMeasure k w (F_i i)).toReal < ⊤ := by
      simp_rw [h_toReal_eq, hwF_sum]
      exact hwF_lt_top
    have hsumm : Summable (fun i : ℕ ↦ (weightedMeasure k w (F_i i)).toReal) :=
      summable_of_tsum_ofReal_ne_top (fun _ ↦ ENNReal.toReal_nonneg) hsumm_enn.ne
    have heq_real : ∑' i : ℕ, (weightedMeasure k w (F_i i)).toReal =
        (weightedMeasure k w F).toReal := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm]
      simp_rw [h_toReal_eq, hwF_sum, ENNReal.ofReal_toReal htop.2]
    exact ⟨hsumm, heq_real⟩
  let X_val : ℝ :=
    ((k : ℝ) ^ ((r : ℝ) / 2) * (weightedMeasure k w F).toReal /
      ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (weightedMeasure k w E).toReal ^ (q / p))) ^
      (1 / (p + 1 - δ))
  have hX_pos : 0 < X_val := by
    dsimp [X_val]
    positivity
  let rho : ℝ := 2 * Real.log X_val / Real.log (k : ℝ)
  have hk_log_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hk_rho_half : (k : ℝ) ^ (rho / 2) = X_val := by
    dsimp [rho]
    have hmul : 2 * Real.log X_val / Real.log (k : ℝ) / 2 = Real.log X_val / Real.log (k : ℝ) := by
      ring
    rw [hmul, Real.rpow_def_of_pos hk_pos, mul_div_cancel₀ _ hk_log_pos.ne', Real.exp_log hX_pos]
  have hlevel_pair : ∀ j m : ℕ, m ≤ r → m ≤ j →
      (∑ x ∈ (hEj_fin j).toFinset,
        weightedMeasure k w (F_i ((j - m) + (r - m)) ∩ karySphere k x r)).toReal ≤
      C_scale * min
        ((k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j)
        ((k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))) := by
    intro j m hmr hmj
    set i : ℕ := (j - m) + (r - m)
    have hm_eq : i + 2 * m = j + r := by dsimp [i]; omega
    have hdiff : |(i : ℤ) - j| ≤ r := by rw [abs_le]; omega
    have hpair_enn1 :
        ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F_i i ∩ karySphere k x r) ≤
          (k : ℝ≥0∞) ^ m * weightedMeasure k w (F_i i) := by
      have hterm_ind : ∀ x ∈ (hEj_fin j).toFinset,
          weightedMeasure k w (F_i i ∩ karySphere k x r) =
            ∑ y ∈ (hFi_fin i).toFinset, if y ∈ karySphere k x r then (w y : ℝ≥0∞) else 0 := by
        intro x _
        have hfin_int : (F_i i ∩ karySphere k x r).Finite :=
          (hFi_fin i).subset Set.inter_subset_left
        rw [weightedMeasure_finite_eq_sum w hfin_int]
        rw [← Finset.sum_filter (p := fun y ↦ y ∈ karySphere k x r) (f := fun y ↦ (w y : ℝ≥0∞))]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext y
        simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff]
      have hcard_y : ∀ y ∈ (hFi_fin i).toFinset,
          (∑ x ∈ (hEj_fin j).toFinset, if y ∈ karySphere k x r then (w y : ℝ≥0∞) else 0) ≤
            (k : ℝ≥0∞) ^ m * (w y : ℝ≥0∞) := by
        intro y hy
        have hy_lvl : y ∈ karyLevel k i := ((hFi_fin i).mem_toFinset.mp hy).2
        have hfilt_eq :
            (∑ x ∈ (hEj_fin j).toFinset, if y ∈ karySphere k x r then (w y : ℝ≥0∞) else 0) =
              ∑ _x ∈ (hEj_fin j).toFinset.filter (fun x ↦ y ∈ karySphere k x r),
                (w y : ℝ≥0∞) :=
          (Finset.sum_filter (p := fun x ↦ y ∈ karySphere k x r)
            (f := fun _ ↦ (w y : ℝ≥0∞))).symm
        rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul]
        gcongr
        have hfilt_sub : ((hEj_fin j).toFinset.filter (fun x ↦ y ∈ karySphere k x r) :
            Set (KaryTreeVertex k)) ⊆ {x ∈ karyLevel k j | y ∈ karySphere k x r} := by
          intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
          exact ⟨hx.1.2, hx.2⟩
        have hcard_le : ((hEj_fin j).toFinset.filter (fun x ↦ y ∈ karySphere k x r)).card ≤
            k ^ m := by
          calc ((hEj_fin j).toFinset.filter (fun x ↦ y ∈ karySphere k x r)).card
              = (((hEj_fin j).toFinset.filter (fun x ↦ y ∈ karySphere k x r) :
                  Set (KaryTreeVertex k))).ncard := (Set.ncard_coe_finset _).symm
            _ ≤ ({x ∈ karyLevel k j | y ∈ karySphere k x r}).ncard :=
                Set.ncard_le_ncard hfilt_sub ((finite_karyLevel k j).subset fun x hx ↦ hx.1)
            _ ≤ k ^ m := ncard_filter_karySphere_le hy_lvl hm_eq
        exact_mod_cast hcard_le
      have hsum_comm_eq :
          (∑ x ∈ (hEj_fin j).toFinset,
              ∑ y ∈ (hFi_fin i).toFinset, if y ∈ karySphere k x r then (w y : ℝ≥0∞) else 0) =
            ∑ y ∈ (hFi_fin i).toFinset,
              ∑ x ∈ (hEj_fin j).toFinset, if y ∈ karySphere k x r then (w y : ℝ≥0∞) else 0 :=
        Finset.sum_comm
      rw [Finset.sum_congr rfl hterm_ind, hsum_comm_eq]
      calc ∑ y ∈ (hFi_fin i).toFinset,
              ∑ x ∈ (hEj_fin j).toFinset,
                (if y ∈ karySphere k x r then (w y : ℝ≥0∞) else 0)
          ≤ ∑ y ∈ (hFi_fin i).toFinset, (k : ℝ≥0∞) ^ m * (w y : ℝ≥0∞) :=
            Finset.sum_le_sum fun y hy ↦ hcard_y y hy
        _ = (k : ℝ≥0∞) ^ m * ∑ y ∈ (hFi_fin i).toFinset, (w y : ℝ≥0∞) :=
            (Finset.mul_sum _ _ _).symm
        _ = (k : ℝ≥0∞) ^ m * weightedMeasure k w (F_i i) := by
            rw [weightedMeasure_finite_eq_sum w (hFi_fin i)]
    have hpair_enn2 :
        ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F_i i ∩ karySphere k x r) ≤
          ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
            (k : ℝ) ^ ((r : ℝ) * δ)) * weightedMeasure k w (E_j j) ^ (q / p) := by
      have hterm_le : ∀ x ∈ (hEj_fin j).toFinset,
          weightedMeasure k w (F_i i ∩ karySphere k x r) ≤
            ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
              (k : ℝ) ^ ((r : ℝ) * δ)) * (w x : ℝ≥0∞) ^ (q / p) := by
        intro x hx
        have hx_lvl : x ∈ karyLevel k j := ((hEj_fin j).mem_toFinset.mp hx).2
        have hsub : F_i i ∩ karySphere k x r ⊆ karyLevel k i ∩ karySphere k x r :=
          Set.inter_subset_inter_left _ Set.inter_subset_right
        exact (measure_mono hsub).trans (hW r i j hdiff x hx_lvl)
      calc ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F_i i ∩ karySphere k x r)
          ≤ ∑ x ∈ (hEj_fin j).toFinset,
              ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
                (k : ℝ) ^ ((r : ℝ) * δ)) * (w x : ℝ≥0∞) ^ (q / p) :=
            Finset.sum_le_sum hterm_le
        _ = ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
              (k : ℝ) ^ ((r : ℝ) * δ)) *
              ∑ x ∈ (hEj_fin j).toFinset, (w x : ℝ≥0∞) ^ (q / p) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
              (k : ℝ) ^ ((r : ℝ) * δ)) *
              (∑ x ∈ (hEj_fin j).toFinset, (w x : ℝ≥0∞)) ^ (q / p) := by
            gcongr
            calc ∑ x ∈ (hEj_fin j).toFinset, (w x : ℝ≥0∞) ^ (q / p)
                = ∑ x : ↑(hEj_fin j).toFinset, (w x.1 : ℝ≥0∞) ^ (q / p) :=
                  (Finset.sum_coe_sort (hEj_fin j).toFinset (fun x ↦ (w x : ℝ≥0∞) ^ (q / p))).symm
              _ = ∑' x : ↑(hEj_fin j).toFinset, (w x.1 : ℝ≥0∞) ^ (q / p) :=
                  (tsum_fintype _).symm
              _ ≤ (∑' x : ↑(hEj_fin j).toFinset, (w x.1 : ℝ≥0∞)) ^ (q / p) :=
                  tsum_rpow_le_rpow_tsum_real hqp _
              _ = (∑ x : ↑(hEj_fin j).toFinset, (w x.1 : ℝ≥0∞)) ^ (q / p) := by
                  rw [tsum_fintype]
              _ = (∑ x ∈ (hEj_fin j).toFinset, (w x : ℝ≥0∞)) ^ (q / p) := by
                  rw [Finset.sum_coe_sort (hEj_fin j).toFinset (fun x ↦ (w x : ℝ≥0∞))]
        _ = ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
              (k : ℝ) ^ ((r : ℝ) * δ)) * weightedMeasure k w (E_j j) ^ (q / p) := by
            rw [weightedMeasure_finite_eq_sum w (hEj_fin j)]
    have hb1 : (∑ x ∈ (hEj_fin j).toFinset,
          weightedMeasure k w (F_i i ∩ karySphere k x r)).toReal ≤
        C_scale * ((k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i) := by
      have hR_ne_top : (k : ℝ≥0∞) ^ m * weightedMeasure k w (F_i i) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)) (hFi_lt_top i).ne
      have h1 := ENNReal.toReal_mono hR_ne_top hpair_enn1
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h1
      have h_eq : (k : ℝ) ^ m * (weightedMeasure k w (F_i i)).toReal =
          (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i := by
        dsimp [B]
        have hkne : (k : ℝ) ^ i ≠ 0 := pow_ne_zero i hk_pos.ne'
        have hexp : (m : ℝ) + i = ((r : ℝ) + i + j) / 2 := by
          have : (i : ℝ) + 2 * m = j + r := by exact_mod_cast hm_eq
          linarith
        have hpow_add : (k : ℝ) ^ m * (k : ℝ) ^ i = (k : ℝ) ^ (((r : ℝ) + i + j) / 2) := by
          rw [← Real.rpow_natCast (k : ℝ) m, ← Real.rpow_natCast (k : ℝ) i,
            ← Real.rpow_add hk_pos, hexp]
        calc (k : ℝ) ^ m * (weightedMeasure k w (F_i i)).toReal
            = ((k : ℝ) ^ m * (k : ℝ) ^ i) *
                ((weightedMeasure k w (F_i i)).toReal / (k : ℝ) ^ i) := by
              field_simp [hkne]
          _ = (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i := by rw [hpow_add]
      rw [h_eq] at h1
      have hC1 : 1 ≤ C_scale := le_max_right _ _
      calc (∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F_i i ∩ karySphere k x r)).toReal
          ≤ 1 * ((k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i) := by linarith
        _ ≤ C_scale * ((k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i) :=
            mul_le_mul_of_nonneg_right hC1
              (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hB_nn i))
    have hb2 : (∑ x ∈ (hEj_fin j).toFinset,
          weightedMeasure k w (F_i i ∩ karySphere k x r)).toReal ≤
        C_scale * ((k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j) := by
      have hEpow_ne_top : weightedMeasure k w (E_j j) ^ (q / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (hEj_lt_top j).ne
      have hR_ne_top : ENNReal.ofReal (C₀ * (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) *
            (k : ℝ) ^ ((r : ℝ) * δ)) * weightedMeasure k w (E_j j) ^ (q / p) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEpow_ne_top
      have h2 := ENNReal.toReal_mono hR_ne_top hpair_enn2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← ENNReal.toReal_rpow] at h2
      have h_eq : (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
            (weightedMeasure k w (E_j j)).toReal ^ (q / p) =
          (k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j := by
        dsimp [A]
        have hkne : (k : ℝ) ^ ((p - δ) * j) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        have hcombine : (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
              (k : ℝ) ^ ((p - δ) * j) =
            (k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
          congr 1
          ring
        calc (k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
              (weightedMeasure k w (E_j j)).toReal ^ (q / p)
            = ((k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
                (k : ℝ) ^ ((p - δ) * j)) *
                ((weightedMeasure k w (E_j j)).toReal ^ (q / p) / (k : ℝ) ^ ((p - δ) * j)) := by
              field_simp [hkne]
          _ = (k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j := by
              rw [hcombine]
      have hC0_le : C₀ ≤ C_scale := le_max_left _ _
      calc (∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F_i i ∩ karySphere k x r)).toReal
          ≤ C₀ * ((k : ℝ) ^ ((((r : ℝ) + i - j) / 2) * (p - δ)) * (k : ℝ) ^ ((r : ℝ) * δ) *
              (weightedMeasure k w (E_j j)).toReal ^ (q / p)) := by
            linarith
        _ = C₀ * ((k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j) := by
            rw [h_eq]
        _ ≤ C_scale * ((k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j) :=
            mul_le_mul_of_nonneg_right hC0_le
              (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hA_nn j))
    rw [mul_min_of_nonneg _ _ hC_scale_pos.le]
    exact le_min hb2 hb1
  have hj_bound : ∀ j : ℕ,
      (∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r)).toReal ≤
        C_scale * (∑ m ∈ Finset.range (min r j + 1),
          (if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
            (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) *
              A j
          else 0) +
          ∑ m ∈ Finset.range (min r j + 1),
            (if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
              (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
            else 0)) := by
    intro j
    have hsplit_x : ∀ x ∈ (hEj_fin j).toFinset,
        weightedMeasure k w (F ∩ karySphere k x r) =
          ∑ m ∈ Finset.range (min r j + 1),
            weightedMeasure k w (F_i ((j - m) + (r - m)) ∩ karySphere k x r) := by
      intro x hx
      have hxj : x ∈ karyLevel k j := ((hEj_fin j).mem_toFinset.mp hx).2
      have hset : F ∩ karySphere k x r =
          ⋃ m ∈ Finset.range (min r j + 1), F_i ((j - m) + (r - m)) ∩ karySphere k x r := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, mem_karyLevel_iff, F_i]
        constructor
        · rintro ⟨hyF, hyS⟩
          obtain ⟨m, hmr, hmj, hm_eq, -⟩ :=
            (dist_eq_iff_exists_confluent_depth hxj (by rfl : y ∈ karyLevel k y.1.length)).mp
              (mem_karySphere_iff.mp hyS)
          exact ⟨m, by omega, ⟨hyF, by omega⟩, hyS⟩
        · rintro ⟨m, _, ⟨hyF, _⟩, hyS⟩
          exact ⟨hyF, hyS⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (min r j + 1) : Set ℕ)
          (fun m ↦ F_i ((j - m) + (r - m)) ∩ karySphere k x r) := by
        intro m₁ hm₁ m₂ hm₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy₁ hy₂
        have hlen₁ := mem_karyLevel_iff.mp hy₁.1.2
        have hlen₂ := mem_karyLevel_iff.mp hy₂.1.2
        simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
        omega
      rw [hset]
      exact measure_biUnion_finset hdisj (fun _ _ ↦ .of_discrete)
    have hsum_enn : ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r) =
        ∑ m ∈ Finset.range (min r j + 1),
          ∑ x ∈ (hEj_fin j).toFinset,
            weightedMeasure k w (F_i ((j - m) + (r - m)) ∩ karySphere k x r) := by
      rw [Finset.sum_congr rfl hsplit_x, Finset.sum_comm]
    have hfin_m : ∀ m ∈ Finset.range (min r j + 1),
        ∑ x ∈ (hEj_fin j).toFinset,
          weightedMeasure k w (F_i ((j - m) + (r - m)) ∩ karySphere k x r) ≠ ⊤ := fun m _ ↦
      (ENNReal.sum_lt_top.mpr fun x _ ↦
        weightedMeasure_finite_lt_top w (Set.Finite.subset (hFi_fin _)
          Set.inter_subset_left)).ne
    rw [hsum_enn, ENNReal.toReal_sum hfin_m]
    have hterm_split : ∀ m ∈ Finset.range (min r j + 1),
        (∑ x ∈ (hEj_fin j).toFinset,
          weightedMeasure k w (F_i ((j - m) + (r - m)) ∩ karySphere k x r)).toReal ≤
        C_scale * (
          (if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
            (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) *
              A j
          else 0) +
          (if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
            (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
          else 0)) := by
      intro m hm
      have hm_le : m ≤ min r j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hlp := hlevel_pair j m (hm_le.trans (min_le_left r j)) (hm_le.trans (min_le_right r j))
      by_cases hlt : ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho
      · simp only [hlt, ↓reduceIte, not_le.mpr hlt, add_zero]
        exact hlp.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_scale_pos.le)
      · have hle : (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) := le_of_not_gt hlt
        simp only [hlt, ↓reduceIte, hle, zero_add]
        exact hlp.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_scale_pos.le)
    calc ∑ m ∈ Finset.range (min r j + 1),
            (∑ x ∈ (hEj_fin j).toFinset,
              weightedMeasure k w (F_i ((j - m) + (r - m)) ∩ karySphere k x r)).toReal
        ≤ ∑ m ∈ Finset.range (min r j + 1), C_scale * (
            (if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
              (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) *
                A j
            else 0) +
            (if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
              (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
            else 0)) := Finset.sum_le_sum hterm_split
      _ = C_scale * (∑ m ∈ Finset.range (min r j + 1),
            (if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
              (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) *
                A j
            else 0) +
            ∑ m ∈ Finset.range (min r j + 1),
              (if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
                (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
              else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hpart1_j : ∀ j : ℕ,
      (∑ m ∈ Finset.range (min r j + 1),
        if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
          (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j
        else 0) ≤
      C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
        ((k : ℝ) ^ ((p - δ) * j) * A j)) := by
    intro j
    let idx : ℕ → ℕ := fun m ↦ (j - m) + (r - m)
    let S_j : Finset ℕ := ((Finset.range (min r j + 1)).filter
      (fun m : ℕ ↦ ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho)).image idx
    have hinj : Set.InjOn idx (Finset.range (min r j + 1) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      dsimp [idx] at heq
      omega
    have hsum_img :
        ∑ m ∈ Finset.range (min r j + 1),
          (if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
            (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j
          else 0) =
        ∑ i ∈ S_j, (k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j := by
      rw [← Finset.sum_filter]
      dsimp [S_j]
      rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ ↦
        hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hm₁).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hm₂).1))]
    rw [hsum_img]
    have hsplit_clean : ∀ i : ℕ,
        (k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) * A j =
          ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (k : ℝ) ^ (-(p - δ) / 2 * j) *
            ((k : ℝ) ^ ((p - δ) * j) * A j)) *
            ((k : ℝ) ^ ((p - δ) / 2)) ^ (i : ℝ) := fun i ↦ by
      have hpow_i : ((k : ℝ) ^ ((p - δ) / 2)) ^ (i : ℝ) = (k : ℝ) ^ ((p - δ) / 2 * i) := by
        rw [← Real.rpow_mul hk_pos.le]
      have hpow_comb :
          (k : ℝ) ^ (((r : ℝ) + i + j) * (p - δ) / 2 + (r : ℝ) * δ) =
            (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (k : ℝ) ^ (-(p - δ) / 2 * j) *
              (k : ℝ) ^ ((p - δ) * j) * (k : ℝ) ^ ((p - δ) / 2 * i) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        congr 1; ring
      rw [hpow_i, hpow_comb]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_clean i, ← Finset.mul_sum]
    have hS_ub : ∀ i ∈ S_j, (i : ℝ) ≤ (j : ℝ) + rho := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
      have hm1 := (Finset.mem_filter.mp hm).1
      have hm2 := (Finset.mem_filter.mp hm).2
      have hm_le : m ≤ min r j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm1)
      have hmj : m ≤ j := hm_le.trans (min_le_right r j)
      have hmr : m ≤ r := hm_le.trans (min_le_left r j)
      have heq_r : ((idx m : ℕ) : ℝ) = ((j : ℝ) - m + ((r : ℝ) - m)) := by
        dsimp [idx]
        push_cast [hmj, hmr]
        ring
      linarith
    have hgeom := finset_sum_rpow_le_of_le hk_rpow_pδ S_j hS_ub
    have hrpow_j : ((k : ℝ) ^ ((p - δ) / 2)) ^ ((j : ℝ) + rho) =
        (k : ℝ) ^ ((p - δ) / 2 * j) * X_val ^ (p - δ) := by
      rw [← Real.rpow_mul hk_pos.le, mul_add, Real.rpow_add hk_pos]
      have hX_pow : (k : ℝ) ^ ((p - δ) / 2 * rho) = X_val ^ (p - δ) := by
        have hmul : (p - δ) / 2 * rho = (rho / 2) * (p - δ) := by ring
        rw [hmul, Real.rpow_mul hk_pos.le, hk_rho_half]
      rw [hX_pow]
    have hcoeff_nn : 0 ≤ (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (k : ℝ) ^ (-(p - δ) / 2 * j) *
        ((k : ℝ) ^ ((p - δ) * j) * A j) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hk_pos.le _))
        (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hA_nn j))
    calc ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (k : ℝ) ^ (-(p - δ) / 2 * j) *
            ((k : ℝ) ^ ((p - δ) * j) * A j)) *
          ∑ i ∈ S_j, ((k : ℝ) ^ ((p - δ) / 2)) ^ (i : ℝ)
        ≤ ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (k : ℝ) ^ (-(p - δ) / 2 * j) *
            ((k : ℝ) ^ ((p - δ) * j) * A j)) *
          (C_geom1 * ((k : ℝ) ^ ((p - δ) / 2)) ^ ((j : ℝ) + rho)) :=
          mul_le_mul_of_nonneg_left hgeom hcoeff_nn
      _ = C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
            ((k : ℝ) ^ ((p - δ) * j) * A j)) := by
          rw [hrpow_j]
          have hcancel : (k : ℝ) ^ (-(p - δ) / 2 * j) * (k : ℝ) ^ ((p - δ) / 2 * j) = 1 := by
            rw [← Real.rpow_add hk_pos]
            have h0 : -(p - δ) / 2 * (j : ℝ) + (p - δ) / 2 * (j : ℝ) = 0 := by ring
            rw [h0, Real.rpow_zero]
          calc ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (k : ℝ) ^ (-(p - δ) / 2 * j) *
                  ((k : ℝ) ^ ((p - δ) * j) * A j)) *
                (C_geom1 * ((k : ℝ) ^ ((p - δ) / 2 * j) * X_val ^ (p - δ)))
              = C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
                  ((k : ℝ) ^ ((p - δ) * j) * A j)) *
                  ((k : ℝ) ^ (-(p - δ) / 2 * j) * (k : ℝ) ^ ((p - δ) / 2 * j)) := by ring
            _ = C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
                  ((k : ℝ) ^ ((p - δ) * j) * A j)) := by rw [hcancel, mul_one]
  have hpart2_sum : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
        if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
          (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
        else 0) ≤
      C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * (weightedMeasure k w F).toReal) := by
    intro N
    have hsplit_i : ∀ i : ℕ,
        (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
          if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
            (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
          else 0) ≤
        C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * ((k : ℝ) ^ i * B i)) := by
      intro i
      let T_i : Finset ℕ := (Finset.range N).filter (fun j ↦ (j : ℝ) ≤ (i : ℝ) - rho)
      have hm_le1 : ∀ j ∈ Finset.range N,
          (∑ m ∈ Finset.range (min r j + 1),
            if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
              (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
            else 0) ≤
          if (j : ℝ) ≤ (i : ℝ) - rho then (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i else 0 := by
        intro j _
        by_cases hle : (j : ℝ) ≤ (i : ℝ) - rho
        · simp only [hle, ↓reduceIte]
          have hcard : ((Finset.range (min r j + 1)).filter
              (fun m ↦ (j - m) + (r - m) = i ∧
                (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro m₁ hm₁ m₂ hm₂
            simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
            omega
          have hle_sum :
              (∑ m ∈ Finset.range (min r j + 1),
                if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
                  (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
                else 0) =
              (((Finset.range (min r j + 1)).filter
                (fun m ↦ (j - m) + (r - m) = i ∧
                  (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ))).card : ℝ) *
                ((k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hle_sum]
          have hcard_r : (((Finset.range (min r j + 1)).filter
              (fun m ↦ (j - m) + (r - m) = i ∧
                (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ))).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          calc (((Finset.range (min r j + 1)).filter
                  (fun m ↦ (j - m) + (r - m) = i ∧
                    (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ))).card : ℝ) *
                  ((k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i)
              ≤ 1 * ((k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i) :=
                mul_le_mul_of_nonneg_right hcard_r
                  (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hB_nn i))
            _ = (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i := one_mul _
        · simp only [hle, ↓reduceIte]
          refine Finset.sum_nonpos fun m hm ↦ ?_
          have hm_le : m ≤ min r j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmj : m ≤ j := hm_le.trans (min_le_right r j)
          have hmr : m ≤ r := hm_le.trans (min_le_left r j)
          by_cases hcond : (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)
          · exfalso
            apply hle
            have heq_r : ((j - m) + (r - m) : ℝ) = (i : ℝ) := by
              have : ((j - m) + (r - m) : ℝ) = (((j - m) + (r - m) : ℕ) : ℝ) := by
                push_cast [hmj, hmr]; ring
              rw [this, hcond.1]
            linarith [hcond.2]
          · simp [hcond]
      have hsum_j_le :
          (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
            if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
              (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
            else 0) ≤
          ∑ j ∈ T_i, (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i := by
        calc (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
              if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
                (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
              else 0)
            ≤ ∑ j ∈ Finset.range N,
                (if (j : ℝ) ≤ (i : ℝ) - rho then
                  (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
                else 0) := Finset.sum_le_sum hm_le1
          _ = ∑ j ∈ T_i, (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i := by
              rw [← Finset.sum_filter]
      have hterm_factor : ∀ j : ℕ,
          (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i =
            ((k : ℝ) ^ ((r : ℝ) / 2) * (k : ℝ) ^ (-(i : ℝ) / 2) * ((k : ℝ) ^ i * B i)) *
              ((k : ℝ) ^ (1 / 2 : ℝ)) ^ (j : ℝ) := fun j ↦ by
        have h1 : ((k : ℝ) ^ (1 / 2 : ℝ)) ^ (j : ℝ) = (k : ℝ) ^ ((j : ℝ) / 2) := by
          rw [← Real.rpow_mul hk_pos.le]
          congr 1; ring
        have h2 : (k : ℝ) ^ (-(i : ℝ) / 2) * (k : ℝ) ^ i = (k : ℝ) ^ ((i : ℝ) / 2) := by
          rw [← Real.rpow_natCast (k : ℝ) i, ← Real.rpow_add hk_pos]
          congr 1; ring
        rw [h1]
        have hcomb : (k : ℝ) ^ (((r : ℝ) + i + j) / 2) =
            (k : ℝ) ^ ((r : ℝ) / 2) * (k : ℝ) ^ ((i : ℝ) / 2) * (k : ℝ) ^ ((j : ℝ) / 2) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
          congr 1; ring
        rw [hcomb, ← h2]
        ring
      have hT_ub : ∀ j ∈ T_i, (j : ℝ) ≤ (i : ℝ) - rho := fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hgeom := finset_sum_rpow_le_of_le hk_rpow_half T_i hT_ub
      have hrpow_i : ((k : ℝ) ^ (1 / 2 : ℝ)) ^ ((i : ℝ) - rho) =
          (k : ℝ) ^ ((i : ℝ) / 2) * X_val⁻¹ := by
        rw [← Real.rpow_mul hk_pos.le, mul_sub, Real.rpow_sub hk_pos]
        have hX_inv : (k : ℝ) ^ (1 / 2 * rho) = X_val := by
          have hmul : (1 / 2 : ℝ) * rho = rho / 2 := by ring
          rw [hmul, hk_rho_half]
        rw [hX_inv, div_eq_mul_inv]
        congr 1
        congr 1
        ring
      have hcoeff_nn : 0 ≤ (k : ℝ) ^ ((r : ℝ) / 2) * (k : ℝ) ^ (-(i : ℝ) / 2) *
          ((k : ℝ) ^ i * B i) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hk_pos.le _))
          (mul_nonneg (pow_nonneg hk_pos.le _) (hB_nn i))
      calc (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
              if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
                (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
              else 0)
          ≤ ∑ j ∈ T_i, (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i := hsum_j_le
        _ = ((k : ℝ) ^ ((r : ℝ) / 2) * (k : ℝ) ^ (-(i : ℝ) / 2) * ((k : ℝ) ^ i * B i)) *
              ∑ j ∈ T_i, ((k : ℝ) ^ (1 / 2 : ℝ)) ^ (j : ℝ) := by
            rw [Finset.sum_congr rfl fun j _ ↦ hterm_factor j, ← Finset.mul_sum]
        _ ≤ ((k : ℝ) ^ ((r : ℝ) / 2) * (k : ℝ) ^ (-(i : ℝ) / 2) * ((k : ℝ) ^ i * B i)) *
              (C_geom2 * ((k : ℝ) ^ (1 / 2 : ℝ)) ^ ((i : ℝ) - rho)) :=
            mul_le_mul_of_nonneg_left hgeom hcoeff_nn
        _ = C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * ((k : ℝ) ^ i * B i)) := by
            rw [hrpow_i]
            have hcancel : (k : ℝ) ^ (-(i : ℝ) / 2) * (k : ℝ) ^ ((i : ℝ) / 2) = 1 := by
              rw [← Real.rpow_add hk_pos]
              have h0 : -(i : ℝ) / 2 + (i : ℝ) / 2 = 0 := by ring
              rw [h0, Real.rpow_zero]
            calc ((k : ℝ) ^ ((r : ℝ) / 2) * (k : ℝ) ^ (-(i : ℝ) / 2) * ((k : ℝ) ^ i * B i)) *
                  (C_geom2 * ((k : ℝ) ^ ((i : ℝ) / 2) * X_val⁻¹))
                = C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * ((k : ℝ) ^ i * B i)) *
                    ((k : ℝ) ^ (-(i : ℝ) / 2) * (k : ℝ) ^ ((i : ℝ) / 2)) := by ring
              _ = C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * ((k : ℝ) ^ i * B i)) := by
                  rw [hcancel, mul_one]
    have hsplit_inner : ∀ j ∈ Finset.range N, ∀ m ∈ Finset.range (min r j + 1),
        (if (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
          (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
        else 0) =
        ∑ i ∈ Finset.range (N + r + 1),
          if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
            (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
          else 0 := by
      intro j hj m _
      have hjN : j < N := Finset.mem_range.mp hj
      have hi_lt : (j - m) + (r - m) ∈ Finset.range (N + r + 1) :=
        Finset.mem_range.mpr (by omega)
      by_cases hcond : (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)
      · simp only [hcond, ↓reduceIte, and_true]
        rw [Finset.sum_eq_single_of_mem ((j - m) + (r - m)) hi_lt]
        · simp
        · intro i _ hne
          simp [hne.symm]
      · simp only [hcond, ↓reduceIte, and_false, Finset.sum_const_zero]
    calc (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
            if (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
              (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
            else 0)
        = ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
            ∑ i ∈ Finset.range (N + r + 1),
              if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
                (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
              else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          exact hsplit_inner j hj m hm
      _ = ∑ i ∈ Finset.range (N + r + 1), ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
            if (j - m) + (r - m) = i ∧ (j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ) then
              (k : ℝ) ^ (((r : ℝ) + i + j) / 2) * B i
            else 0 := by
          rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ ≤ ∑ i ∈ Finset.range (N + r + 1),
            C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * ((k : ℝ) ^ i * B i)) :=
          Finset.sum_le_sum fun i _ ↦ hsplit_i i
      _ = C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ *
            ∑ i ∈ Finset.range (N + r + 1), (k : ℝ) ^ i * B i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C_geom2 * ((k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * (weightedMeasure k w F).toReal) := by
          gcongr
          calc ∑ i ∈ Finset.range (N + r + 1), (k : ℝ) ^ i * B i
              ≤ ∑' i : ℕ, (k : ℝ) ^ i * B i :=
                hBsum.1.sum_le_tsum (Finset.range (N + r + 1)) (fun i _ ↦ by
                  exact mul_nonneg (pow_nonneg hk_pos.le _) (hB_nn i))
            _ = (weightedMeasure k w F).toReal := hBsum.2
  have hopt_eq1 :
      (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
          (weightedMeasure k w E).toReal ^ (q / p) =
        (k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
          (weightedMeasure k w E).toReal ^ (1 / p) *
          (weightedMeasure k w F).toReal ^ (1 - 1 / q) := by
    have h1q : 1 / q = (1 - α * p) / p := by
      rw [hpq, eq_div_iff hp_pos.ne', sub_mul, one_div_mul_cancel hp_pos.ne']
    have hfrac_den : p + 1 - δ = p / (1 - α * p) := by
      rw [eq_div_iff h1αp_pos.ne']
      dsimp [δ]
      rw [sub_mul, div_mul_cancel₀ _ h1αp_pos.ne']
      ring
    have hfrac_num : p - δ = (p - 1 + α * p) / (1 - α * p) := by
      rw [eq_div_iff h1αp_pos.ne']
      dsimp [δ]
      rw [sub_mul, div_mul_cancel₀ _ h1αp_pos.ne']
      ring
    have hfrac1 : (p - δ) / (p + 1 - δ) = 1 - 1 / q := by
      rw [hfrac_den, hfrac_num, h1q, div_div_div_cancel_right₀ h1αp_pos.ne',
        div_eq_iff hp_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp_pos.ne']
      ring
    have hfrac4 : (p + δ) / 2 - ((p + δ) / 2 - 1 / 2) * (1 - 1 / q) = 1 - p * α := by
      have h1 : 1 - 1 / q = (p - 1 + α * p) / p := by
        rw [h1q, eq_div_iff hp_pos.ne', sub_mul, div_mul_cancel₀ _ hp_pos.ne']
        ring
      have hpd : p + δ = (p + 1 - α * p - 2 * α * p ^ 2) / (1 - α * p) := by
        rw [eq_div_iff h1αp_pos.ne']
        dsimp [δ]
        rw [add_mul, div_mul_cancel₀ _ h1αp_pos.ne']
        ring
      have hsub : (p + δ) / 2 - 1 / 2 = (p - 2 * α * p ^ 2) / (2 * (1 - α * p)) := by
        rw [hpd, eq_div_iff (mul_ne_zero two_ne_zero h1αp_pos.ne')]
        calc ((p + 1 - α * p - 2 * α * p ^ 2) / (1 - α * p) / 2 - 1 / 2) * (2 * (1 - α * p))
            = (p + 1 - α * p - 2 * α * p ^ 2) / (1 - α * p) * (1 - α * p) - (1 - α * p) := by
              ring
          _ = p - 2 * α * p ^ 2 := by
              rw [div_mul_cancel₀ _ h1αp_pos.ne']
              ring
      rw [h1, hsub, hpd]
      apply mul_right_cancel₀ (mul_ne_zero hp_pos.ne' h1αp_pos.ne')
      calc ((p + 1 - α * p - 2 * α * p ^ 2) / (1 - α * p) / 2 -
              (p - 2 * α * p ^ 2) / (2 * (1 - α * p)) * ((p - 1 + α * p) / p)) * (p * (1 - α * p))
          = ((p + 1 - α * p - 2 * α * p ^ 2) / (1 - α * p) * (1 - α * p)) * (p / 2) -
              ((p - 2 * α * p ^ 2) / (2 * (1 - α * p)) * (2 * (1 - α * p))) *
                ((p - 1 + α * p) / p * p) / 2 := by ring
        _ = (p + 1 - α * p - 2 * α * p ^ 2) * (p / 2) -
              (p - 2 * α * p ^ 2) * (p - 1 + α * p) / 2 := by
            rw [div_mul_cancel₀ _ h1αp_pos.ne',
              div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h1αp_pos.ne'),
              div_mul_cancel₀ _ hp_pos.ne']
        _ = (1 - p * α) * (p * (1 - α * p)) := by ring
    have hX_pow : X_val ^ (p - δ) =
        ((k : ℝ) ^ ((r : ℝ) / 2 - (p + δ) / 2 * (r : ℝ)) * (weightedMeasure k w F).toReal /
          (weightedMeasure k w E).toReal ^ (q / p)) ^ (1 - 1 / q) := by
      dsimp [X_val]
      rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div, hfrac1]
      congr 1
      have hk_div : (k : ℝ) ^ ((r : ℝ) / 2) / (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) =
          (k : ℝ) ^ ((r : ℝ) / 2 - (p + δ) / 2 * (r : ℝ)) := (Real.rpow_sub hk_pos _ _).symm
      rw [← hk_div]
      ring
    rw [hX_pow, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul (by positivity)]
    have hE_exp : (weightedMeasure k w E).toReal ^ (q / p) /
        (weightedMeasure k w E).toReal ^ ((q / p) * (1 - 1 / q)) =
        (weightedMeasure k w E).toReal ^ (1 / p) := by
      rw [← Real.rpow_sub hwE_pos]
      congr 1
      have h1 : (q / p) * (1 - 1 / q) = q / p - 1 / p := by
        field_simp [hp_pos.ne', hq_pos.ne']
      linarith
    have hk_exp : (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) *
        (k : ℝ) ^ (((r : ℝ) / 2 - (p + δ) / 2 * (r : ℝ)) * (1 - 1 / q)) =
        (k : ℝ) ^ ((r : ℝ) * (1 - p * α)) := by
      rw [← Real.rpow_add hk_pos]
      congr 1
      have hlin : (p + δ) / 2 * (r : ℝ) +
          ((r : ℝ) / 2 - (p + δ) / 2 * (r : ℝ)) * (1 - 1 / q) =
          (r : ℝ) * ((p + δ) / 2 - ((p + δ) / 2 - 1 / 2) * (1 - 1 / q)) := by ring
      rw [hlin, hfrac4]
    calc (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) *
          ((k : ℝ) ^ (((r : ℝ) / 2 - (p + δ) / 2 * (r : ℝ)) * (1 - 1 / q)) *
            (weightedMeasure k w F).toReal ^ (1 - 1 / q) /
            (weightedMeasure k w E).toReal ^ ((q / p) * (1 - 1 / q))) *
          (weightedMeasure k w E).toReal ^ (q / p)
        = ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) *
            (k : ℝ) ^ (((r : ℝ) / 2 - (p + δ) / 2 * (r : ℝ)) * (1 - 1 / q))) *
            ((weightedMeasure k w E).toReal ^ (q / p) /
              (weightedMeasure k w E).toReal ^ ((q / p) * (1 - 1 / q))) *
            (weightedMeasure k w F).toReal ^ (1 - 1 / q) := by ring
      _ = (k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
            (weightedMeasure k w E).toReal ^ (1 / p) *
            (weightedMeasure k w F).toReal ^ (1 - 1 / q) := by
          rw [hk_exp, hE_exp]
  have hopt_eq2 :
      (k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * (weightedMeasure k w F).toReal =
        (k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
          (weightedMeasure k w E).toReal ^ (1 / p) *
          (weightedMeasure k w F).toReal ^ (1 - 1 / q) := by
    have hX_inv : (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
          (weightedMeasure k w E).toReal ^ (q / p) =
        (k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * (weightedMeasure k w F).toReal := by
      have hX_eq : X_val ^ (p + 1 - δ) =
          (k : ℝ) ^ ((r : ℝ) / 2) * (weightedMeasure k w F).toReal /
            ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (weightedMeasure k w E).toReal ^ (q / p)) := by
        dsimp [X_val]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1δ_pos.ne', Real.rpow_one]
      have hX_split : X_val ^ (p + 1 - δ) = X_val ^ (p - δ) * X_val := by
        have : p + 1 - δ = (p - δ) + 1 := by ring
        rw [this, Real.rpow_add hX_pos, Real.rpow_one]
      rw [hX_split] at hX_eq
      have hne_E :
          (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (weightedMeasure k w E).toReal ^ (q / p) ≠ 0 := by
        positivity
      have hmul := congrArg (· * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) *
        (weightedMeasure k w E).toReal ^ (q / p) * X_val⁻¹)) hX_eq
      calc (k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
            (weightedMeasure k w E).toReal ^ (q / p)
          = (X_val ^ (p - δ) * X_val) *
              ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) *
                (weightedMeasure k w E).toReal ^ (q / p) * X_val⁻¹) := by
            field_simp [hX_pos.ne']
        _ = ((k : ℝ) ^ ((r : ℝ) / 2) * (weightedMeasure k w F).toReal /
              ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * (weightedMeasure k w E).toReal ^ (q / p))) *
              ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) *
                (weightedMeasure k w E).toReal ^ (q / p) * X_val⁻¹) := hmul
        _ = (k : ℝ) ^ ((r : ℝ) / 2) * X_val⁻¹ * (weightedMeasure k w F).toReal := by
            field_simp [hne_E]
    linarith
  have hN_bound : ∀ N : ℕ,
      (∑ j ∈ Finset.range N,
        ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r)).toReal ≤
      C_tot * ((k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
        (weightedMeasure k w E).toReal ^ (1 / p) *
        (weightedMeasure k w F).toReal ^ (1 - 1 / q)) := by
    intro N
    have hfin_j : ∀ j ∈ Finset.range N,
        ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r) ≠ ⊤ := fun j _ ↦
      (ENNReal.sum_lt_top.mpr fun x _ ↦
        weightedMeasure_finite_lt_top w
          ((finite_karySphere k x r).subset Set.inter_subset_right)).ne
    rw [ENNReal.toReal_sum hfin_j]
    have hpart1_sum :
        ∑ j ∈ Finset.range N,
          (∑ m ∈ Finset.range (min r j + 1),
            if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
              (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 + (r : ℝ) * δ) *
                A j
            else 0) ≤
        C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
          (weightedMeasure k w E).toReal ^ (q / p)) := by
      calc ∑ j ∈ Finset.range N,
            (∑ m ∈ Finset.range (min r j + 1),
              if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
                (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 +
                  (r : ℝ) * δ) * A j
              else 0)
          ≤ ∑ j ∈ Finset.range N,
              C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
                ((k : ℝ) ^ ((p - δ) * j) * A j)) :=
            Finset.sum_le_sum fun j _ ↦ hpart1_j j
        _ = C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
              ∑ j ∈ Finset.range N, (k : ℝ) ^ ((p - δ) * j) * A j) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ C_geom1 * ((k : ℝ) ^ ((p + δ) / 2 * (r : ℝ)) * X_val ^ (p - δ) *
              (weightedMeasure k w E).toReal ^ (q / p)) := by
            gcongr
            calc ∑ j ∈ Finset.range N, (k : ℝ) ^ ((p - δ) * j) * A j
                ≤ ∑' j : ℕ, (k : ℝ) ^ ((p - δ) * j) * A j :=
                  hAsum.1.sum_le_tsum (Finset.range N) (fun j _ ↦
                    mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hA_nn j))
              _ ≤ (weightedMeasure k w E).toReal ^ (q / p) := hAsum.2
    calc ∑ j ∈ Finset.range N,
          (∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r)).toReal
        ≤ ∑ j ∈ Finset.range N, C_scale * (
            (∑ m ∈ Finset.range (min r j + 1),
              if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
                (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 +
                  (r : ℝ) * δ) * A j
              else 0) +
            ∑ m ∈ Finset.range (min r j + 1),
              if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
                (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
              else 0) :=
          Finset.sum_le_sum fun j _ ↦ hj_bound j
      _ = C_scale * (
            (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
              if ((j - m) + (r - m) : ℝ) < (j : ℝ) + rho then
                (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) * (p - δ) / 2 +
                  (r : ℝ) * δ) * A j
              else 0) +
            (∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (min r j + 1),
              if ((j : ℝ) + rho ≤ ((j - m) + (r - m) : ℝ)) then
                (k : ℝ) ^ (((r : ℝ) + ((j - m) + (r - m) : ℕ) + j) / 2) * B ((j - m) + (r - m))
              else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C_scale * (
            C_geom1 * ((k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
              (weightedMeasure k w E).toReal ^ (1 / p) *
              (weightedMeasure k w F).toReal ^ (1 - 1 / q)) +
            C_geom2 * ((k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
              (weightedMeasure k w E).toReal ^ (1 / p) *
              (weightedMeasure k w F).toReal ^ (1 - 1 / q))) := by
          gcongr
          · rw [← hopt_eq1]
            exact hpart1_sum
          · rw [← hopt_eq2]
            exact hpart2_sum N
      _ = C_tot * ((k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
            (weightedMeasure k w E).toReal ^ (1 / p) *
            (weightedMeasure k w F).toReal ^ (1 - 1 / q)) := by
          dsimp [C_tot]; ring
  have htsum_split :
      ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) =
        ∑' j : ℕ, ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r) := by
    let g : KaryTreeVertex k → ℝ≥0∞ := fun x ↦ weightedMeasure k w (F ∩ karySphere k x r)
    calc ∑' x : E, g x
        = ∑' x : KaryTreeVertex k, E.indicator g x := tsum_subtype E g
      _ = ∫⁻ x, E.indicator g x ∂Measure.count := (lintegral_count _).symm
      _ = ∫⁻ x in E, g x ∂Measure.count := lintegral_indicator .of_discrete _
      _ = ∑' j : ℕ, ∫⁻ x in E_j j, g x ∂Measure.count := by
          have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ E_j j) := by
            intro j₁ j₂ hne
            rw [Function.onFun, Set.disjoint_left]
            intro x hx₁ hx₂
            exact hne ((mem_karyLevel_iff.mp hx₁.2).symm.trans (mem_karyLevel_iff.mp hx₂.2))
          have hunion : E = ⋃ j : ℕ, E_j j := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_karyLevel_iff, E_j]
            exact ⟨fun hx ↦ ⟨x.1.length, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
          conv_lhs => rw [hunion]
          exact lintegral_iUnion (fun _ ↦ .of_discrete) hdisj _
      _ = ∑' j : ℕ, ∑ x ∈ (hEj_fin j).toFinset, g x := by
          refine tsum_congr fun j ↦ ?_
          conv_lhs => rw [← (hEj_fin j).coe_toFinset]
          rw [lintegral_finset]
          simp
  have hRHS_eq :
      ENNReal.ofReal C_tot * (k : ℝ≥0∞) ^ ((1 - p * α) / (1 - α) * (r : ℝ) * (1 - α)) *
        weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q) =
      ENNReal.ofReal (C_tot * ((k : ℝ) ^ ((r : ℝ) * (1 - p * α)) *
        (weightedMeasure k w E).toReal ^ (1 / p) *
        (weightedMeasure k w F).toReal ^ (1 - 1 / q))) := by
    have hE_eq : weightedMeasure k w E ^ (1 / p) =
        ENNReal.ofReal ((weightedMeasure k w E).toReal ^ (1 / p)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal htop.1]
    have hF_eq : weightedMeasure k w F ^ (1 - 1 / q) =
        ENNReal.ofReal ((weightedMeasure k w F).toReal ^ (1 - 1 / q)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1q_nn,
        ENNReal.ofReal_toReal htop.2]
    rw [hk_eps_eq, hE_eq, hF_eq,
      ← ENNReal.ofReal_mul hC_tot_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC_tot_pos.le (Real.rpow_nonneg hk_pos.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC_tot_pos.le (Real.rpow_nonneg hk_pos.le _))
        (by positivity))]
    ring_nf
  rw [htsum_split, hRHS_eq, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hfin_sum : ∑ j ∈ Finset.range N,
      ∑ x ∈ (hEj_fin j).toFinset, weightedMeasure k w (F ∩ karySphere k x r) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.sum_lt_top.mpr fun x _ ↦ ?_).ne
    exact weightedMeasure_finite_lt_top w ((finite_karySphere k x r).subset Set.inter_subset_right)
  rw [← ENNReal.ofReal_toReal hfin_sum]
  exact ENNReal.ofReal_le_ofReal (hN_bound N)

/-- Boundedness of $\mathcal{S}_\alpha$ from the single-scale weight criterion: if `2 ≤ k`,
`1 / q = 1 / p - α` (`0 < α < 1`, `1 < p < 1 / α`), and `w` satisfies
`IsLevelScaleWeight k p q α w`, then $\mathcal{S}_\alpha : L^p(w) \to L^q(w)$ boundedly. -/
theorem sphericalFracMaximal_bound_of_levelScale_cond {k : ℕ}
    [MeasurableSpace (KaryTreeVertex k)] [DiscreteMeasurableSpace (KaryTreeVertex k)]
    (hk : 2 ≤ k) {p q α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α) {w : KaryTreeVertex k → ℝ≥0}
    (hw : IsLevelScaleWeight k p q α w) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k w) q (sphericalFracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hαp_lt1 : α * p < 1 := by
    rw [lt_div_iff₀ hα0] at hpα
    linarith
  have hq_inv_pos : 0 < 1 / q := by
    rw [hpq, sub_pos, lt_div_iff₀ hp_pos]
    linarith
  have hp_le_q : p ≤ q := by
    have hinv : 1 / q < 1 / p := by linarith
    simpa using (one_div_lt_one_div_of_lt hq_inv_pos hinv).le
  exact sphericalFracMaximal_bound hk hp1 hp_le_q hα0.le hα1
    (inWeightClass_of_levelScale_cond hk hα0 hα1 hp1 hpα hpq hw)

/-- Boundedness of $M_\alpha$ from the single-scale weight criterion: if `2 ≤ k`,
`1 / q = 1 / p - α` (`0 < α < 1`, `1 < p < 1 / α`), and `w` satisfies
`IsLevelScaleWeight k p q α w`, then $M_\alpha : L^p(w) \to L^q(w)$ boundedly. -/
theorem fracMaximal_bound_of_levelScale_cond {k : ℕ}
    [MeasurableSpace (KaryTreeVertex k)] [DiscreteMeasurableSpace (KaryTreeVertex k)]
    (hk : 2 ≤ k) {p q α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hpq : 1 / q = 1 / p - α) {w : KaryTreeVertex k → ℝ≥0}
    (hw : IsLevelScaleWeight k p q α w) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k w) q (fracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hαp_lt1 : α * p < 1 := by
    rw [lt_div_iff₀ hα0] at hpα
    linarith
  have hq_inv_pos : 0 < 1 / q := by
    rw [hpq, sub_pos, lt_div_iff₀ hp_pos]
    linarith
  have hp_le_q : p ≤ q := by
    have hinv : 1 / q < 1 / p := by linarith
    simpa using (one_div_lt_one_div_of_lt hq_inv_pos hinv).le
  exact fracMaximal_bound hk hp1 hp_le_q hα0.le hα1
    (inWeightClass_of_levelScale_cond hk hα0 hα1 hp1 hpα hpq hw)

end Papers.arxiv_2112_05494
