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

public import Papers.arxiv_2112_05494.DistributionLemma

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Weighted $L^p \to L^q$ Bounds for $\mathcal{S}_\alpha$ and $M_\alpha$ on $\mathcal{T}^k$

This module proves the main weighted boundedness theorem $\mathcal{S}_\alpha : L^p(w) \to L^q(w)$
(Theorem 1.3, `mainthm`), its transfer to $M_\alpha$ (Section 1), and the two-weight extension
(Section 3 Remark) on the infinite rooted $k$-ary tree $\mathcal{T}^k$.

## Main declarations

* `Papers.arxiv_2112_05494.twoWeight_sphericalFracMaximal_bound` and
  `Papers.arxiv_2112_05494.sphericalFracMaximal_bound`: Theorem 1.3 (`mainthm`,
  `main.tex:199-202`) and its two-weight extension (`main.tex:475-484`).
* `Papers.arxiv_2112_05494.twoWeight_fracMaximal_bound` and
  `Papers.arxiv_2112_05494.fracMaximal_bound`: transfer of weighted boundedness from
  $\mathcal{S}_\alpha$ to $M_\alpha$ (`main.tex:169`).

## Source correspondence

* `main.tex`:
  - Theorem 1.3 (`mainthm`, `main.tex:199-202`): `S_α : L^p(w) → L^q(w)` for `1 < p ≤ q < ∞`
    and `w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}`.
  - Section 1 (`main.tex:169`): transfer to `M_α`.
  - Section 3 Remark (`main.tex:475-484`): two-weight extension `(u, v)`.
-/

public section

namespace Papers.arxiv_2112_05494

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-! ### Main Weighted $L^p \to L^q$ Theorems for $\mathcal{S}_\alpha$ and $M_\alpha$ -/

private lemma twoWeight_sphericalFracAvg_Lp_Lq {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u v : KaryTreeVertex k → ℝ≥0} (huv : InTwoWeightClass k p q ε α u v) :
    ∃ (C β : ℝ), 0 < C ∧ 0 < β ∧ β < (1 - ε) * (1 - α) ∧
      ∀ (f : KaryTreeVertex k → ℝ) (r : ℕ),
        lpNorm (weightedMeasure k u) q (fun x ↦ ENNReal.ofReal (sphericalFracAvg k α f x r)) ≤
          ENNReal.ofReal (C * (k : ℝ) ^ (-(r : ℝ) * ((1 - ε) * (1 - α) - β))) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
  rcases huv with ⟨hε0, hε1, C_w, hC_w, hW⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := hp.trans_le hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hqp : 1 ≤ q / p := (one_le_div hp_pos).mpr hpq
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hgap_pos : 0 < (1 - ε) * (1 - α) := mul_pos h1ε h1α
  let β : ℝ := min (1 / 2) (((1 - ε) * (1 - α)) / 2)
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ_lt_1 : β < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hβ_lt_gap : β < (1 - ε) * (1 - α) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hgap_pos)
  obtain ⟨C0, hC0, hdist⟩ := twoWeight_sphericalFracAvg_distribution_le hk hp hpq hα0 hα1
    ⟨hε0, hε1, C_w, hC_w, hW⟩
  have h2β_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hβ_pos)
  have h2qβ_lt1 : (2 : ℝ) ^ (-(q * β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  let Sgeom : ℝ := 1 / (1 - (2 : ℝ) ^ (-(q * β)))
  have hSgeom_pos : 0 < Sgeom := one_div_pos.mpr (sub_pos.mpr h2qβ_lt1)
  let K0 : ℝ := C0 / ((2 : ℝ) ^ β - 1) ^ q
  have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
  let C_tot : ℝ := (q * K0 * (2 ^ p / q ^ (p / q)) ^ (q / p) * Sgeom) ^ (1 / q)
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, β, hC_tot_pos, hβ_pos, hβ_lt_gap, fun f r ↦ ?_⟩
  have hmeas_int : ∀ t ∈ Set.Ioi (0 : ℝ),
      weightedMeasure k u {y | ENNReal.ofReal t < ENNReal.ofReal (sphericalFracAvg k α f y r)} *
        ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
          ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
          (weightedMeasure k v {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^
              (q / p) *
            ENNReal.ofReal (t ^ (q - 1))) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hset_eq : {y | ENNReal.ofReal t < ENNReal.ofReal (sphericalFracAvg k α f y r)} =
        {y | t < sphericalFracAvg k α f y r} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_pos.le
    rw [hset_eq]
    have hdt := hdist f r ht_pos hβ_pos hβ_lt_1
    calc weightedMeasure k u {y | t < sphericalFracAvg k α f y r} *
            ENNReal.ofReal (t ^ (q - 1))
        ≤ (ENNReal.ofReal K0 *
            ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
              ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                weightedMeasure k v
                  {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p)) *
            ENNReal.ofReal (t ^ (q - 1)) := by gcongr
      _ = ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              (weightedMeasure k v
                  {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) *
                ENNReal.ofReal (t ^ (q - 1))) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring
  have hlayer_ub :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          weightedMeasure k u {y | ENNReal.ofReal t < ENNReal.ofReal (sphericalFracAvg k α f y r)} *
            ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            ∫⁻ t in Set.Ioi (0 : ℝ),
              weightedMeasure k v {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^
                  (q / p) *
                ENNReal.ofReal (t ^ (q - 1)) := by
    have hmono := setLIntegral_mono' (μ := volume) measurableSet_Ioi fun t ht ↦ hmeas_int t ht
    have hterm_meas : ∀ n : ℕ, AEMeasurable (fun t : ℝ ↦
        weightedMeasure k v {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^
            (q / p) *
          ENNReal.ofReal (t ^ (q - 1))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro n
      let g₀ : ℝ → ℝ≥0∞ := fun t ↦ if 0 < t then
        weightedMeasure k v {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p)
        else ⊤
      have hanti : Antitone g₀ := by
        intro a b hab
        dsimp [g₀]
        by_cases ha : 0 < a
        · have hb : 0 < b := lt_of_lt_of_le ha hab
          simp only [ha, hb, ↓reduceIte]
          refine ENNReal.rpow_le_rpow (measure_mono fun y hy ↦ ?_) (by positivity)
          exact hy.trans (div_le_div_of_nonneg_left (by positivity) ha hab)
        · simp only [ha, ↓reduceIte, le_top]
      have hgm : AEMeasurable g₀ (volume.restrict (Set.Ioi (0 : ℝ))) :=
        hanti.measurable.aemeasurable
      have hm1 : AEMeasurable (fun t : ℝ ↦
          weightedMeasure k v
            {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
        refine hgm.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        simp [g₀, ht0]
      exact hm1.mul (by fun_prop)
    have hsum_meas : AEMeasurable (fun t : ℝ ↦
        ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            (weightedMeasure k v
                {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) *
              ENNReal.ofReal (t ^ (q - 1)))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      Finset.aemeasurable_fun_sum _ fun n _ ↦ (hterm_meas n).const_mul _
    have hRHS_eq :
        ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
              ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                (weightedMeasure k v
                    {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) *
                  ENNReal.ofReal (t ^ (q - 1))) =
          ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                weightedMeasure k v
                    {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) *
                  ENNReal.ofReal (t ^ (q - 1)) := by
      rw [lintegral_const_mul'' _ hsum_meas, lintegral_finsetSum' _ (fun n _ ↦
        (hterm_meas n).const_mul _)]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [lintegral_const_mul'' _ (hterm_meas n)]
    exact hmono.trans_eq hRHS_eq
  have hmink_term : ∀ n : ℕ,
      ∫⁻ t in Set.Ioi (0 : ℝ),
          weightedMeasure k v {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^
              (q / p) *
            ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
          ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) ^ (q / p) *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
    intro n
    let R : ℝ → KaryTreeVertex k → Prop := fun t y ↦
      t ∈ Set.Ioi (0 : ℝ) ∧ (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t
    have hR_meas : MeasurableSet {z : ℝ × KaryTreeVertex k | R z.1 z.2} := by
      have h1 : MeasurableSet {z : ℝ × KaryTreeVertex k | z.1 ∈ Set.Ioi (0 : ℝ)} :=
        measurableSet_Ioi.preimage measurable_fst
      have h2 : MeasurableSet {z : ℝ × KaryTreeVertex k |
          (2 : ℝ) ^ n / 2 ≤ |f z.2| * (k : ℝ) ^ ((r : ℝ) * α) / z.1} := by
        have hf_meas : Measurable (fun z : ℝ × KaryTreeVertex k ↦
            |f z.2| * (k : ℝ) ^ ((r : ℝ) * α)) :=
          (Measurable.of_discrete :
            Measurable (fun y : KaryTreeVertex k ↦ |f y| * (k : ℝ) ^ ((r : ℝ) * α))).comp
            measurable_snd
        exact measurableSet_le measurable_const (hf_meas.div measurable_fst)
      exact h1.inter h2
    have hL_eq :
        ∫⁻ t in Set.Ioi (0 : ℝ),
            weightedMeasure k v {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^
                (q / p) *
              ENNReal.ofReal (t ^ (q - 1)) =
          ∫⁻ t, ENNReal.ofReal (t ^ (q - 1)) *
              (∫⁻ y in {y | R t y}, (1 : ℝ≥0∞) ∂weightedMeasure k v) ^ (q / p)
            ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hset : {y | R t y} = {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} := by
        ext y
        simp only [Set.mem_ofPred_eq, R]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
      rw [hset, setLIntegral_one, mul_comm]
    rw [hL_eq]
    have hmink :=
      TauCeti.lintegral_mul_setLIntegral_rpow_le (ν := volume.restrict (Set.Ioi (0 : ℝ)))
        (μ := weightedMeasure k v) (R := R) hR_meas
        (w := fun t ↦ ENNReal.ofReal (t ^ (q - 1))) (by fun_prop)
        (g := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const hqp
    have hinner : ∀ y : KaryTreeVertex k,
        (∫⁻ t, {t | R t y}.indicator (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t
            ∂volume.restrict (Set.Ioi (0 : ℝ))) ^ (q / p)⁻¹ =
          ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) *
            ENNReal.ofReal (|f y| ^ p * (k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) := by
      intro y
      let a_y : ℝ := |f y| * (k : ℝ) ^ ((r : ℝ) * α) / ((2 : ℝ) ^ n / 2)
      have hay_nn : 0 ≤ a_y := by positivity
      have hIoo_ae :
          ∫⁻ t in Set.Ioi (0 : ℝ),
              {t | R t y}.indicator (fun s ↦ ENNReal.ofReal (s ^ (q - 1))) t =
            ENNReal.ofReal (a_y ^ q / q) := by
        have hcongr : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            {t | R t y}.indicator (fun s ↦ ENNReal.ofReal (s ^ (q - 1))) t =
              (Set.Ioo (0 : ℝ) a_y).indicator (fun s ↦ ENNReal.ofReal (s ^ (q - 1))) t := by
          have hae_mem : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ∈ Set.Ioi (0 : ℝ) :=
            ae_restrict_mem measurableSet_Ioi
          have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ a_y := by
            rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
            have hsub : {x | ¬x ≠ a_y} ∩ Set.Ioi 0 ⊆ {a_y} := fun x hx ↦ by
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not,
                Set.mem_singleton_iff] at hx ⊢
              exact hx.1
            exact measure_mono_null hsub (measure_singleton a_y)
          filter_upwards [hae_mem, hae_ne] with t ht hne
          have ht_pos : (0 : ℝ) < t := ht
          have hmem_iff : R t y ↔ t ≤ a_y := by
            dsimp [R, a_y]
            have hden : (0 : ℝ) < (2 : ℝ) ^ n / 2 := by positivity
            rw [and_iff_right ht, le_div_iff₀ ht_pos, mul_comm, ← le_div_iff₀ hden]
          by_cases hlt : t < a_y
          · simp [Set.indicator, hmem_iff.mpr hlt.le, ht_pos, hlt]
          · push Not at hlt
            have hgt : a_y < t := lt_of_le_of_ne hlt hne.symm
            have hnotR : ¬ R t y := fun hr ↦ not_le_of_gt hgt (hmem_iff.mp hr)
            have hnotI : t ∉ Set.Ioo (0 : ℝ) a_y := fun hi ↦ not_lt_of_ge hlt hi.2
            simp [Set.indicator, hnotR, hnotI]
        rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self,
          TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hay_nn, sub_add_cancel]
      rw [hIoo_ae]
      have hreal_pow : (a_y ^ q / q) ^ (p / q) =
          ((2 : ℝ) ^ p / q ^ (p / q)) *
            (|f y| ^ p * (k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) := by
        have hq_ne0 : q ≠ 0 := hq_pos.ne'
        have h_ay_eq : a_y = 2 * (|f y| * (k : ℝ) ^ ((r : ℝ) * α) / (2 : ℝ) ^ n) := by
          dsimp [a_y]; ring
        rw [Real.div_rpow (Real.rpow_nonneg hay_nn _) hq_pos.le,
          ← Real.rpow_mul hay_nn, mul_div_cancel₀ _ hq_ne0, h_ay_eq,
          Real.mul_rpow (by norm_num) (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (abs_nonneg _) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul (by norm_num)]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [inv_div, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        hreal_pow, ENNReal.ofReal_mul (by positivity)]
    have heLp_eq : ∫⁻ y, ‖f y‖ₑ ^ p ∂weightedMeasure k v =
        eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ p := by
      rw [← lpNorm_real_eq_eLpNorm (weightedMeasure k v) hp_pos f, lpNorm_def,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    calc ∫⁻ t, ENNReal.ofReal (t ^ (q - 1)) *
            (∫⁻ y in {y | R t y}, (1 : ℝ≥0∞) ∂weightedMeasure k v) ^ (q / p)
          ∂(volume.restrict (Set.Ioi (0 : ℝ)))
        ≤ (∫⁻ y, 1 * (∫⁻ t, {t | R t y}.indicator (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t
            ∂volume.restrict (Set.Ioi (0 : ℝ))) ^ (q / p)⁻¹ ∂weightedMeasure k v) ^ (q / p) := hmink
      _ = (∫⁻ y, ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) *
            ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) *
            ‖f y‖ₑ ^ p ∂weightedMeasure k v) ^ (q / p) := by
          congr 1
          refine lintegral_congr fun y ↦ ?_
          rw [one_mul, hinner y]
          have hnorm_p : ENNReal.ofReal (|f y| ^ p) = ‖f y‖ₑ ^ p := by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
          rw [← hnorm_p]
          have hsplit : |f y| ^ p * (k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p) =
              ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) * |f y| ^ p := by ring
          rw [hsplit, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      _ = (ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) *
            ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) *
            ∫⁻ y, ‖f y‖ₑ ^ p ∂weightedMeasure k v) ^ (q / p) := by
          congr 1
          rw [← lintegral_const_mul _ (Measurable.of_discrete)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
            ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) ^ (q / p) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
          rw [heLp_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_div_cancel₀ _ hp_pos.ne']
  have hsum_terms_le :
      ENNReal.ofReal (q : ℝ) *
          (ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                weightedMeasure k v
                    {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) *
                  ENNReal.ofReal (t ^ (q - 1))) ≤
        ENNReal.ofReal (C_tot ^ q * (k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
    have hterm_combine : ∀ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
          ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
          (ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
            ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) ^ (q / p) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q) =
        ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
          ENNReal.ofReal ((k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * q * β)) *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
      intro n _
      have hk_enn_pow :
          ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) ^ (q / p) =
            ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * q) / (2 : ℝ) ^ (n * q)) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul (by norm_num)]
        congr 2
        · congr 1; field_simp [hp_pos.ne']
        · congr 1; field_simp [hp_pos.ne']
      rw [hk_enn_pow]
      have hreal_prod :
          ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
            ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            ((k : ℝ) ^ ((r : ℝ) * α * q) / (2 : ℝ) ^ (n * q)) =
          (k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β)) *
            (2 : ℝ) ^ (-(n : ℝ) * q * β) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul (by norm_num)]
        have h2n_ne : (2 : ℝ) ^ ((n : ℝ) * q) ≠ 0 := by positivity
        have h_cancel : ((2 : ℝ) ^ ((n : ℝ) * q) *
              ((k : ℝ) ^ ((r : ℝ) * (q * β)) / (2 : ℝ) ^ ((n : ℝ) * (q * β))) *
              ((k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) / (k : ℝ) ^ ((r : ℝ) * q))) *
              ((k : ℝ) ^ ((r : ℝ) * α * q) / (2 : ℝ) ^ ((n : ℝ) * q)) =
            ((k : ℝ) ^ ((r : ℝ) * (q * β)) * (k : ℝ) ^ ((r : ℝ) * q * ε * (1 - α)) *
                (k : ℝ) ^ ((r : ℝ) * α * q) / (k : ℝ) ^ ((r : ℝ) * q)) *
              ((2 : ℝ) ^ ((n : ℝ) * (q * β)))⁻¹ := by
          field_simp [h2n_ne]
        rw [h_cancel, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos,
          ← Real.rpow_sub hk_pos, ← Real.rpow_neg (by norm_num)]
        congr 2
        · ring
        · ring
      calc ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
              ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
            (ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
              ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * q) / (2 : ℝ) ^ (n * q)) *
              eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q)
          = ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
              (ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * q) / (2 : ℝ) ^ (n * q))) *
              eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
              (ENNReal.ofReal ((k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * q * β))) *
              eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
            rw [← ENNReal.ofReal_mul (by positivity), hreal_prod,
              ENNReal.ofReal_mul (by positivity)]
        _ = _ := by ring
    have hgeom_bound : ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * q * β)) ≤ ENNReal.ofReal Sgeom := by
      have hterm_geom : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ) * q * β) =
          ((2 : ℝ) ^ (-(q * β))) ^ n := by
        intro n
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(q * β))) n, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [hterm_geom]
      rw [geom_sum_eq h2qβ_lt1.ne]
      have hneg_div : (((2 : ℝ) ^ (-(q * β))) ^ (Nat.log 2 (k ^ r) + 1) - 1) /
            ((2 : ℝ) ^ (-(q * β)) - 1) =
          (1 - ((2 : ℝ) ^ (-(q * β))) ^ (Nat.log 2 (k ^ r) + 1)) /
            (1 - (2 : ℝ) ^ (-(q * β))) := by
        have h1 : (2 : ℝ) ^ (-(q * β)) - 1 ≠ 0 := sub_ne_zero.mpr h2qβ_lt1.ne
        have h2 : 1 - (2 : ℝ) ^ (-(q * β)) ≠ 0 := sub_ne_zero.mpr h2qβ_lt1.ne'
        field_simp [h1, h2]
        ring
      rw [hneg_div]
      have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(q * β)) := sub_pos.mpr h2qβ_lt1
      have hpow_nn : 0 ≤ ((2 : ℝ) ^ (-(q * β))) ^ (Nat.log 2 (k ^ r) + 1) := by positivity
      calc (1 - ((2 : ℝ) ^ (-(q * β))) ^ (Nat.log 2 (k ^ r) + 1)) / (1 - (2 : ℝ) ^ (-(q * β)))
          ≤ 1 / (1 - (2 : ℝ) ^ (-(q * β))) := by gcongr; linarith
        _ = Sgeom := rfl
    calc ENNReal.ofReal q *
            (ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
              ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                ∫⁻ t in Set.Ioi (0 : ℝ),
                  weightedMeasure k v
                      {y | (2 : ℝ) ^ n / 2 ≤ |f y| * (k : ℝ) ^ ((r : ℝ) * α) / t} ^ (q / p) *
                    ENNReal.ofReal (t ^ (q - 1)))
        ≤ ENNReal.ofReal q *
            (ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
              ENNReal.ofReal ((2 : ℝ) ^ (n * q) * ((k : ℝ) ^ r / (2 : ℝ) ^ n) ^ (q * β) *
                ((k : ℝ) ^ (r * q * ε * (1 - α)) / (k : ℝ) ^ (r * q))) *
                (ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
                  ENNReal.ofReal ((k : ℝ) ^ ((r : ℝ) * α * p) / (2 : ℝ) ^ (n * p)) ^ (q / p) *
                  eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q)) := by
          gcongr with n
          exact hmink_term n
      _ = ENNReal.ofReal q *
            (ENNReal.ofReal K0 * ∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
              ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) *
                ENNReal.ofReal ((k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * q * β)) *
                eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q) := by
          congr 2
          refine Finset.sum_congr rfl fun n hn ↦ hterm_combine n hn
      _ = (ENNReal.ofReal q * ENNReal.ofReal K0 *
              ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p)) *
            ENNReal.ofReal ((k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
            (∑ n ∈ Finset.range (Nat.log 2 (k ^ r) + 1),
              ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * q * β))) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ (ENNReal.ofReal q * ENNReal.ofReal K0 *
              ENNReal.ofReal ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p)) *
            ENNReal.ofReal ((k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
            ENNReal.ofReal Sgeom *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
          gcongr
      _ = ENNReal.ofReal (C_tot ^ q * (k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
          have hCpow : C_tot ^ q = q * K0 * ((2 : ℝ) ^ p / q ^ (p / q)) ^ (q / p) * Sgeom := by
            dsimp [C_tot]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          rw [ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hCpow]
          ring
  have hlint_tot :
      ∫⁻ x, ENNReal.ofReal (sphericalFracAvg k α f x r) ^ q ∂weightedMeasure k u ≤
        ENNReal.ofReal (C_tot ^ q * (k : ℝ) ^ (-(r : ℝ) * q * ((1 - ε) * (1 - α) - β))) *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) ^ q := by
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (weightedMeasure k u)
      (Measurable.of_discrete.aemeasurable) hq_pos]
    exact (mul_le_mul_right hlayer_ub (ENNReal.ofReal q)).trans hsum_terms_le
  rw [lpNorm_def]
  have hrpow := ENNReal.rpow_le_rpow hlint_tot (one_div_nonneg.mpr hq_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hk_pos.le,
    mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  congr 2
  field_simp [hq_pos.ne']

/-- Two-weight boundedness for `S_α` when `2 ≤ k`, `1 < p ≤ q`, `0 ≤ α < 1`, and
`InTwoWeightClass k p q ε α u v`: `S_α` maps `L^p(v)` to `L^q(u)` boundedly. -/
theorem twoWeight_sphericalFracMaximal_bound {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u v : KaryTreeVertex k → ℝ≥0} (huv : InTwoWeightClass k p q ε α u v) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k u) q (sphericalFracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := hp.trans_le hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  obtain ⟨C0, β, hC0, hβ0, hβ_lt, hAvg⟩ :=
    twoWeight_sphericalFracAvg_Lp_Lq hk hp hpq hα0 hα1 huv
  let δ : ℝ := (1 - ε) * (1 - α) - β
  have hδ_pos : 0 < δ := sub_pos.mpr hβ_lt
  have hkδ_lt : (k : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  let C_tot : ℝ := C0 / (1 - (k : ℝ) ^ (-δ))
  have hC_tot_pos : 0 < C_tot := div_pos hC0 (sub_pos.mpr hkδ_lt)
  refine ⟨C_tot, hC_tot_pos, fun f ↦ ?_⟩
  have hpt : ∀ x : KaryTreeVertex k,
      sphericalFracMaximal k α f x ≤
        ∫⁻ r : ℕ, ENNReal.ofReal (sphericalFracAvg k α f x r) ∂Measure.count := by
    intro x
    rw [sphericalFracMaximal_def]
    refine iSup_le fun r ↦ ?_
    rw [lintegral_count]
    exact le_tsum (fun s ↦ ENNReal.ofReal (sphericalFracAvg k α f x s)) r
  have hmono_norm : lpNorm (weightedMeasure k u) q (sphericalFracMaximal k α f) ≤
      lpNorm (weightedMeasure k u) q (fun x ↦
        ∫⁻ r : ℕ, ENNReal.ofReal (sphericalFracAvg k α f x r) ∂Measure.count) := by
    rw [lpNorm_def, lpNorm_def]
    gcongr with x
    exact hpt x
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := weightedMeasure k u) (ν := Measure.count)
    (f := fun x (r : ℕ) ↦ ENNReal.ofReal (sphericalFracAvg k α f x r))
    (Measurable.of_discrete.aemeasurable) hq1.le
  have hr_sum :
      ∫⁻ r : ℕ, (∫⁻ x, ENNReal.ofReal (sphericalFracAvg k α f x r) ^ q
            ∂weightedMeasure k u) ^ (1 / q) ∂Measure.count ≤
        ENNReal.ofReal C_tot * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
    rw [lintegral_count]
    have hterm : ∀ r : ℕ,
        (∫⁻ x, ENNReal.ofReal (sphericalFracAvg k α f x r) ^ q
            ∂weightedMeasure k u) ^ (1 / q) ≤
          ENNReal.ofReal (C0 * ((k : ℝ) ^ (-δ)) ^ r) *
            eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
      intro r
      have h := hAvg f r
      rw [lpNorm_def] at h
      have heq : (k : ℝ) ^ (-(r : ℝ) * δ) = ((k : ℝ) ^ (-δ)) ^ r := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (-δ)) r, ← Real.rpow_mul hk_pos.le]
        congr 1; ring
      simpa only [δ, heq] using h
    have hsum_le : ∑' r : ℕ, (∫⁻ x, ENNReal.ofReal (sphericalFracAvg k α f x r) ^ q
            ∂weightedMeasure k u) ^ (1 / q) ≤
        (∑' r : ℕ, ENNReal.ofReal (C0 * ((k : ℝ) ^ (-δ)) ^ r)) *
          eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
      calc ∑' r : ℕ, (∫⁻ x, ENNReal.ofReal (sphericalFracAvg k α f x r) ^ q
              ∂weightedMeasure k u) ^ (1 / q)
          ≤ ∑' r : ℕ, ENNReal.ofReal (C0 * ((k : ℝ) ^ (-δ)) ^ r) *
              eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := tsum_le_tsum hterm
        _ = _ := ENNReal.tsum_mul_right
    have hgeom : ∑' r : ℕ, ENNReal.ofReal (C0 * ((k : ℝ) ^ (-δ)) ^ r) = ENNReal.ofReal C_tot := by
      have hsumm : Summable (fun r : ℕ ↦ C0 * ((k : ℝ) ^ (-δ)) ^ r) :=
        (summable_geometric_of_lt_one (by positivity) hkδ_lt).mul_left C0
      have htsum_real : ∑' r : ℕ, C0 * ((k : ℝ) ^ (-δ)) ^ r = C_tot := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hkδ_lt]
        rfl
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm, htsum_real]
    rwa [hgeom] at hsum_le
  refine hmono_norm.trans ?_
  rw [lpNorm_def]
  exact hmink.trans hr_sum

/-- One-weight boundedness of $\mathcal{S}_\alpha$: if `2 ≤ k`, `1 < p ≤ q`, `0 ≤ α < 1`, and
`w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}`, then `S_α` maps `L^p(w)` to `L^q(w)` boundedly. -/
theorem sphericalFracMaximal_bound {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {w : KaryTreeVertex k → ℝ≥0} (hw : InWeightClass k p q ε α w) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k w) q (sphericalFracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k w) := by
  have hq_pos : 0 < q := zero_lt_one.trans (hp.trans_le hpq)
  by_cases hw0 : ∃ z₀ : KaryTreeVertex k, w z₀ ≠ 0
  · exact twoWeight_sphericalFracMaximal_bound hk hp hpq hα0 hα1
      (inTwoWeightClass_self_of_inWeightClass (by omega) hp hpq hα1.le hw0 hw)
  · push Not at hw0
    refine ⟨1, one_pos, fun f ↦ ?_⟩
    have hw_zero : weightedMeasure k w = 0 := by
      ext E _
      rw [weightedMeasure_eq_tsum]
      exact tsum_eq_zero_iff.mpr fun x ↦ by simp [hw0 x.1]
    rw [lpNorm_def, hw_zero]
    simp [hq_pos]

/-- Two-weight boundedness of $M_\alpha$: if `2 ≤ k`, `1 < p ≤ q`, `0 ≤ α < 1`, and
`InTwoWeightClass k p q ε α u v`, then `M_α` maps `L^p(v)` to `L^q(u)` boundedly. -/
theorem twoWeight_fracMaximal_bound {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u v : KaryTreeVertex k → ℝ≥0} (huv : InTwoWeightClass k p q ε α u v) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k u) q (fracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
  obtain ⟨C0, hC0, hS⟩ := twoWeight_sphericalFracMaximal_bound hk hp hpq hα0 hα1 huv
  let cα : ℝ := (2 : ℝ) ^ (1 - α) / (1 - (2 : ℝ) ^ (-(1 - α)))
  have hcα_pos : 0 < cα := by
    have hlt : (2 : ℝ) ^ (-(1 - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (sub_pos.mpr hlt)
  refine ⟨cα * C0, mul_pos hcα_pos hC0, fun f ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans (hp.trans_le hpq)
  calc lpNorm (weightedMeasure k u) q (fracMaximal k α f)
      ≤ lpNorm (weightedMeasure k u) q (fun x ↦
          ENNReal.ofReal cα * sphericalFracMaximal k α f x) := by
        rw [lpNorm_def, lpNorm_def]
        gcongr with x
        exact fracMaximal_le_mul_sphericalFracMaximal hk hα1 f x
    _ = ENNReal.ofReal cα * lpNorm (weightedMeasure k u) q (sphericalFracMaximal k α f) := by
        rw [lpNorm_def, lpNorm_def]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        rw [lintegral_const_mul _ (Measurable.of_discrete),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal cα *
          (ENNReal.ofReal C0 * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v)) := by
        gcongr
        exact hS f
    _ = ENNReal.ofReal (cα * C0) * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k v) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hcα_pos.le]

/-- One-weight boundedness of $M_\alpha$: if `2 ≤ k`, `1 < p ≤ q`, `0 ≤ α < 1`, and
`w ∈ \mathcal{Z}_{p,q}^{\epsilon,\alpha}`, then `M_α` maps `L^p(w)` to `L^q(w)` boundedly. -/
theorem fracMaximal_bound {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q ε α : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {w : KaryTreeVertex k → ℝ≥0} (hw : InWeightClass k p q ε α w) :
    ∃ C > 0, ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k w) q (fracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k w) := by
  have hq_pos : 0 < q := zero_lt_one.trans (hp.trans_le hpq)
  by_cases hw0 : ∃ z₀ : KaryTreeVertex k, w z₀ ≠ 0
  · exact twoWeight_fracMaximal_bound hk hp hpq hα0 hα1
      (inTwoWeightClass_self_of_inWeightClass (by omega) hp hpq hα1.le hw0 hw)
  · push Not at hw0
    refine ⟨1, one_pos, fun f ↦ ?_⟩
    have hw_zero : weightedMeasure k w = 0 := by
      ext E _
      rw [weightedMeasure_eq_tsum]
      exact tsum_eq_zero_iff.mpr fun x ↦ by simp [hw0 x.1]
    rw [lpNorm_def, hw_zero]
    simp [hq_pos]

end Papers.arxiv_2112_05494
