module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.MainRectifiabilityEquivalences
public import Papers.arxiv_2103_16401.EuclideanConesAndRectifiability
public import Papers.arxiv_2103_16401.MetricRectifiability

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Horizontal Graph Counterexamples for Remark 3.2(2) and Proposition 4.11

This module constructs the Cantor-octal horizontal parabolic $C^1$ / Lipschitz graph
counterexamples under standard Lean axioms for Remark 3.2(2) (`main.tex:256–258`) and
Proposition 4.11 (`main.tex:576–580`) when $3 \le m \le n$ in Pertti Mattila,
*Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`), documented
in `README.md#formalization-notes`:

* `ParabolicSpace.exists_quadratic_bound_volume_image_pos`,
* `ParabolicSpace.exists_horizontalGraph_time_image_pos_and_not_null_cover`,
* `ParabolicSpace.not_forall_volume_image_t_eq_zero_of_three_le`,
* `ParabolicSpace.not_forall_exists_null_time_set_of_three_le`,
* `ParabolicSpace.nonvacuous_horizontalGraph_three_le`.

## Formalization notes

See `README.md#formalization-notes` for full citations and repaired counterparts.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

/-! ### 0. Shared Fat Binary Cantor Set ($r = 10 / 21$) -/

section SharedFatCantor

private def cFatWeight (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) * (10 / 21 : ℝ) ^ (k + 1)

private def cFatTail (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N + (5 / 11 : ℝ) * (10 / 21 : ℝ) ^ N

private lemma cFatWeight_nonneg (k : ℕ) : 0 ≤ cFatWeight k := by
  dsimp [cFatWeight]; positivity

private lemma cFatTail_nonneg (N : ℕ) : 0 ≤ cFatTail N := by
  dsimp [cFatTail]; positivity

private lemma cFatTail_le_half_pow (N : ℕ) : cFatTail N ≤ (1 / 2 : ℝ) ^ N := by
  have hpow : (10 / 21 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) N
  dsimp [cFatTail]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma summable_cFatWeight : Summable cFatWeight := by
  unfold cFatWeight
  refine Summable.add ?_ ?_
  · simp_rw [pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
  · simp_rw [pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 10 / 21) (by norm_num)).mul_left _

private lemma tsum_cFatWeight_shift (N : ℕ) :
    (∑' j : ℕ, cFatWeight (j + N)) = cFatTail N := by
  have h1 : (fun j : ℕ ↦ cFatWeight (j + N)) =
      fun j ↦ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ j +
        ((1 / 2 : ℝ) * (10 / 21 : ℝ) ^ (N + 1)) * (10 / 21 : ℝ) ^ j := by
    ext j; dsimp [cFatWeight]
    rw [show j + N + 1 = (N + 1) + j by omega, pow_add, pow_add]; ring
  rw [h1, Summable.tsum_add
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 10 / 21) (by norm_num)).mul_left _),
    tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 10 / 21) (by norm_num)]
  dsimp [cFatTail]; rw [pow_succ', pow_succ']; ring

private def cFatMap (σ : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if σ k then cFatWeight k else 0

private lemma summable_cFatTerm (σ : ℕ → Bool) :
    Summable fun k : ℕ ↦ if σ k then cFatWeight k else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact cFatWeight_nonneg k; exact le_rfl])
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg k]) summable_cFatWeight

private lemma continuous_cFatMap : Continuous cFatMap :=
  continuous_tsum
    (fun k ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then cFatWeight k else 0)).comp (continuous_apply k))
    summable_cFatWeight fun k σ ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by split_ifs <;> [exact cFatWeight_nonneg k; exact le_rfl])]
      split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg k]

private lemma cFatMap_mem_Icc (σ : ℕ → Bool) : cFatMap σ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun k ↦ by split_ifs <;> [exact cFatWeight_nonneg k; exact le_rfl], ?_⟩
  have hle : cFatMap σ ≤ ∑' k : ℕ, cFatWeight k :=
    (summable_cFatTerm σ).tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg k]) summable_cFatWeight
  have h0 := tsum_cFatWeight_shift 0
  simp only [add_zero, cFatTail, pow_zero] at h0
  linarith

private lemma cFatMap_sep_of_first_diff {σ τ : ℕ → Bool} {k : ℕ}
    (hk_ne : σ k ≠ τ k) (hk_eq : ∀ i < k, σ i = τ i) :
    (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k ≤ |cFatMap σ - cFatMap τ| := by
  have hsplit_σ := (summable_cFatTerm σ).sum_add_tsum_nat_add (k + 1)
  have hsplit_τ := (summable_cFatTerm τ).sum_add_tsum_nat_add (k + 1)
  rw [Finset.sum_range_succ] at hsplit_σ hsplit_τ
  have hpre : (∑ i ∈ Finset.range k, if σ i then cFatWeight i else 0) =
      ∑ i ∈ Finset.range k, if τ i then cFatWeight i else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hk_eq i (Finset.mem_range.1 hi)]
  have htail_σ : 0 ≤ ∑' j : ℕ, (if σ (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0) ∧
      (∑' j : ℕ, if σ (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0) ≤ cFatTail (k + 1) := by
    refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact cFatWeight_nonneg _; exact le_rfl], ?_⟩
    rw [← tsum_cFatWeight_shift (k + 1)]
    exact ((summable_cFatTerm σ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg _])
      (summable_cFatWeight.comp_injective (add_left_injective (k + 1)))
  have htail_τ : 0 ≤ ∑' j : ℕ, (if τ (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0) ∧
      (∑' j : ℕ, if τ (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0) ≤ cFatTail (k + 1) := by
    refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact cFatWeight_nonneg _; exact le_rfl], ?_⟩
    rw [← tsum_cFatWeight_shift (k + 1)]
    exact ((summable_cFatTerm τ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg _])
      (summable_cFatWeight.comp_injective (add_left_injective (k + 1)))
  have hgap : cFatWeight k - cFatTail (k + 1) = (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k := by
    dsimp [cFatWeight, cFatTail]; rw [pow_succ', pow_succ']; ring
  have hdiff : cFatMap σ - cFatMap τ =
      ((if σ k then cFatWeight k else 0) - (if τ k then cFatWeight k else 0)) +
        ((∑' j : ℕ, if σ (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0) -
          (∑' j : ℕ, if τ (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0)) := by
    unfold cFatMap; linarith [hsplit_σ, hsplit_τ, hpre]
  rw [hdiff]
  cases hσk : σ k <;> cases hτk : τ k
  · exact False.elim (hk_ne (hσk.trans hτk.symm))
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
    exact le_trans (by linarith [htail_σ.2, htail_τ.1, hgap]) (neg_le_abs _)
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact le_trans (by linarith [htail_σ.1, htail_τ.2, hgap]) (le_abs_self _)
  · exact False.elim (hk_ne (hσk.trans hτk.symm))

private lemma injective_cFatMap : Injective cFatMap := by
  classical
  intro σ τ h
  by_contra hne
  have hex : ∃ j : ℕ, σ j ≠ τ j := Function.ne_iff.1 hne
  let k := Nat.find hex
  have hlo := cFatMap_sep_of_first_diff (Nat.find_spec hex)
    (fun i hi ↦ not_not.1 (Nat.find_min hex hi))
  rw [h, sub_self, abs_zero] at hlo
  linarith [pow_pos (by norm_num : (0 : ℝ) < 10 / 21) k]

private def cFatLeftEnd (N : ℕ) (ω : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, if ω i then cFatWeight i.1 else 0

private lemma cFatMap_mem_prefix_Icc (N : ℕ) (σ : ℕ → Bool) :
    cFatMap σ ∈ Icc (cFatLeftEnd N (fun i : Fin N ↦ σ i.1))
      (cFatLeftEnd N (fun i : Fin N ↦ σ i.1) + cFatTail N) := by
  have hsplit := (summable_cFatTerm σ).sum_add_tsum_nat_add N
  rw [← Fin.sum_univ_eq_sum_range] at hsplit
  have htail_nn : 0 ≤ ∑' j : ℕ, (if σ (j + N) then cFatWeight (j + N) else 0) :=
    tsum_nonneg fun j ↦ by split_ifs <;> [exact cFatWeight_nonneg _; exact le_rfl]
  have htail_le : (∑' j : ℕ, if σ (j + N) then cFatWeight (j + N) else 0) ≤ cFatTail N := by
    rw [← tsum_cFatWeight_shift N]
    exact ((summable_cFatTerm σ).comp_injective (add_left_injective N)).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg _])
      (summable_cFatWeight.comp_injective (add_left_injective N))
  exact ⟨by unfold cFatMap; dsimp [cFatLeftEnd]; linarith,
    by unfold cFatMap; dsimp [cFatLeftEnd]; linarith⟩

private lemma volume_range_cFatMap_ge_half :
    (1 / 2 : ℝ≥0∞) ≤ volume (range cFatMap) := by
  let F_level (N : ℕ) : Set ℝ :=
    ⋃ ω : Fin N → Bool, Icc (cFatLeftEnd N ω) (cFatLeftEnd N ω + cFatTail N)
  have hcomp_range : IsCompact (range cFatMap) := isCompact_range continuous_cFatMap
  have hrange_eq : range cFatMap = ⋂ N : ℕ, F_level N := by
    ext x; constructor
    · rintro ⟨σ, rfl⟩
      exact mem_iInter.2 fun N ↦ mem_iUnion.2 ⟨fun i ↦ σ i.1, cFatMap_mem_prefix_Icc N σ⟩
    · intro hx
      rw [← hcomp_range.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have htend : Tendsto cFatTail atTop (𝓝 0) := by
        unfold cFatTail
        rw [show (0 : ℝ) = (1 / 2) * 0 + (5 / 11) * 0 by norm_num]
        exact Tendsto.add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (1 / 2))
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 10 / 21)
            (by norm_num)).const_mul (5 / 11))
      obtain ⟨N, hN_lt⟩ := ((tendsto_order.1 htend).2 ε hε).exists
      obtain ⟨ω, hxω⟩ := mem_iUnion.1 (mem_iInter.1 hx N)
      let σ : ℕ → Bool := fun j ↦ if hj : j < N then ω ⟨j, hj⟩ else false
      have hσ_eq : cFatMap σ = cFatLeftEnd N ω := by
        have hsplit := (summable_cFatTerm σ).sum_add_tsum_nat_add N
        have htail0 : (∑' j : ℕ, if σ (j + N) then cFatWeight (j + N) else 0) = 0 := by
          simp_rw [show ∀ j : ℕ, (if σ (j + N) then cFatWeight (j + N) else 0) = (0 : ℝ) from
            fun j ↦ by simp [σ, show ¬ j + N < N by omega]]
          exact tsum_zero
        have hsum_eq : (∑ i ∈ Finset.range N, if σ i then cFatWeight i else 0) =
            cFatLeftEnd N ω := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [σ, i.2]
        unfold cFatMap; linarith
      refine ⟨cFatMap σ, ⟨σ, rfl⟩, ?_⟩
      rw [hσ_eq, Real.dist_eq, abs_of_nonneg (by linarith [hxω.1])]
      linarith [hxω.2]
  have hF_anti : Antitone F_level := by
    refine antitone_nat_of_succ_le fun N x hx ↦ ?_
    obtain ⟨ω, hxω⟩ := mem_iUnion.1 hx
    let ω₀ : Fin N → Bool := fun i ↦ ω (Fin.castSucc i)
    have hl_eq : cFatLeftEnd (N + 1) ω =
        cFatLeftEnd N ω₀ + (if ω (Fin.last N) then cFatWeight N else 0) :=
      Fin.sum_univ_castSucc _
    have hlen_eq : cFatWeight N + cFatTail (N + 1) = cFatTail N := by
      dsimp [cFatWeight, cFatTail]; rw [pow_succ', pow_succ']; ring
    refine mem_iUnion.2 ⟨ω₀, ?_, ?_⟩
    · rw [hl_eq] at hxω
      have hnn : 0 ≤ (if ω (Fin.last N) then cFatWeight N else 0) := by
        split_ifs <;> [exact cFatWeight_nonneg N; exact le_rfl]
      linarith [hxω.1]
    · rw [hl_eq] at hxω
      have hle : (if ω (Fin.last N) then cFatWeight N else 0) ≤ cFatWeight N := by
        split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg N]
      linarith [hxω.2, hlen_eq]
  have hF_meas : ∀ N, NullMeasurableSet (F_level N) volume := fun N ↦
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).nullMeasurableSet
  have hF0_fin : volume (F_level 0) ≠ ⊤ := by
    have hsub : F_level 0 ⊆ Icc 0 1 := fun x hx ↦ by
      obtain ⟨ω, hxω⟩ := mem_iUnion.1 hx
      simp only [cFatLeftEnd, Finset.univ_eq_empty, Finset.sum_empty, zero_add, cFatTail,
        pow_zero] at hxω
      exact ⟨hxω.1, hxω.2.trans (by norm_num)⟩
    exact ((measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hF_ge : ∀ N : ℕ, (1 / 2 : ℝ≥0∞) ≤ volume (F_level N) := fun N ↦ by
    have hdisj : Pairwise (Disjoint on fun ω : Fin N → Bool ↦
        Icc (cFatLeftEnd N ω) (cFatLeftEnd N ω + cFatTail N)) := by
      intro ω₁ ω₂ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro x ⟨hx₁, hx₂⟩
      have hex : ∃ i : Fin N, ω₁ i ≠ ω₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      classical
      have hex_nat : ∃ k : ℕ, ∃ hk : k < N, ω₁ ⟨k, hk⟩ ≠ ω₂ ⟨k, hk⟩ := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩
      let k := Nat.find hex_nat
      obtain ⟨hkN0, hk_ne0⟩ := Nat.find_spec hex_nat
      have hkN : k < N := hkN0
      have hk_ne : ω₁ ⟨k, hkN⟩ ≠ ω₂ ⟨k, hkN⟩ := hk_ne0
      have hk_eq : ∀ j (hj : j < k), ω₁ ⟨j, hj.trans hkN⟩ = ω₂ ⟨j, hj.trans hkN⟩ :=
        fun j hj ↦ by by_contra hnej; exact Nat.find_min hex_nat hj ⟨hj.trans hkN, hnej⟩
      have hρ_val : ∀ (ω : Fin N → Bool) (b : Bool),
          cFatMap (fun j ↦ if hj : j < N then ω ⟨j, hj⟩ else b) =
            cFatLeftEnd N ω + (if b then cFatTail N else 0) := fun ω b ↦ by
        let σ := fun j ↦ if hj : j < N then ω ⟨j, hj⟩ else b
        have hsplit := (summable_cFatTerm σ).sum_add_tsum_nat_add N
        have hsum_eq : (∑ i ∈ Finset.range N, if σ i then cFatWeight i else 0) =
            cFatLeftEnd N ω := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [σ, i.2]
        have htail_eq : (∑' j : ℕ, if σ (j + N) then cFatWeight (j + N) else 0) =
            if b then cFatTail N else 0 := by
          have h1 : (fun j : ℕ ↦ if σ (j + N) then cFatWeight (j + N) else 0) =
              fun j ↦ if b then cFatWeight (j + N) else 0 := by
            ext j; simp [σ, show ¬ j + N < N by omega]
          rw [h1]; cases b <;> simp [tsum_cFatWeight_shift N]
        change cFatMap σ = _
        unfold cFatMap; linarith
      have hsep_lt : ∀ (ωa ωb : Fin N → Bool),
          (∀ j (hj : j < k), ωa ⟨j, hj.trans hkN⟩ = ωb ⟨j, hj.trans hkN⟩) →
          ωa ⟨k, hkN⟩ = false → ωb ⟨k, hkN⟩ = true →
          cFatLeftEnd N ωa + cFatTail N < cFatLeftEnd N ωb := by
        intro ωa ωb hpre_ab ha hb
        let σa : ℕ → Bool := fun j ↦ if hj : j < N then ωa ⟨j, hj⟩ else true
        let σb : ℕ → Bool := fun j ↦ if hj : j < N then ωb ⟨j, hj⟩ else false
        have hval_a : cFatMap σa = cFatLeftEnd N ωa + cFatTail N := by
          simpa only [↓reduceIte] using hρ_val ωa true
        have hval_b : cFatMap σb = cFatLeftEnd N ωb := by
          simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hρ_val ωb false
        have hsa := (summable_cFatTerm σa).sum_add_tsum_nat_add (k + 1)
        have hsb := (summable_cFatTerm σb).sum_add_tsum_nat_add (k + 1)
        rw [Finset.sum_range_succ] at hsa hsb
        have hpre : (∑ i ∈ Finset.range k, if σa i then cFatWeight i else 0) =
            ∑ i ∈ Finset.range k, if σb i then cFatWeight i else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hik := Finset.mem_range.1 hi
            simp [σa, σb, hik.trans hkN, hpre_ab i hik]
        have hta : (∑' j : ℕ, if σa (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0) ≤
            cFatTail (k + 1) := by
          rw [← tsum_cFatWeight_shift (k + 1)]
          exact ((summable_cFatTerm σa).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
            (fun j ↦ by split_ifs <;> [exact le_rfl; exact cFatWeight_nonneg _])
            (summable_cFatWeight.comp_injective (add_left_injective (k + 1)))
        have htb : 0 ≤ ∑' j : ℕ, if σb (j + (k + 1)) then cFatWeight (j + (k + 1)) else 0 :=
          tsum_nonneg fun j ↦ by split_ifs <;> [exact cFatWeight_nonneg _; exact le_rfl]
        have hgap : cFatTail (k + 1) < cFatWeight k := by
          have hg : cFatWeight k - cFatTail (k + 1) = (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k := by
            dsimp [cFatWeight, cFatTail]; rw [pow_succ', pow_succ']; ring
          linarith [pow_pos (by norm_num : (0 : ℝ) < 10 / 21) k]
        have hσak : σa k = false := by simp [σa, hkN, ha]
        have hσbk : σb k = true := by simp [σb, hkN, hb]
        unfold cFatMap at hval_a hval_b
        simp only [hσak, hσbk, Bool.false_eq_true, ↓reduceIte] at hsa hsb
        rw [← hval_a, ← hval_b]
        linarith
      cases h1 : ω₁ ⟨k, hkN⟩ <;> cases h2 : ω₂ ⟨k, hkN⟩
      · exact False.elim (hk_ne (h1.trans h2.symm))
      · linarith [hsep_lt ω₁ ω₂ hk_eq h1 h2, hx₁.2, hx₂.1]
      · linarith [hsep_lt ω₂ ω₁ (fun j hj ↦ (hk_eq j hj).symm) h2 h1, hx₂.2, hx₁.1]
      · exact False.elim (hk_ne (h1.trans h2.symm))
    rw [measure_iUnion hdisj (fun _ ↦ measurableSet_Icc)]
    simp only [Real.volume_Icc, add_sub_cancel_left, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [show ((2 ^ N : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ N) by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat],
      ← ENNReal.ofReal_mul (by positivity), hhalf]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [cFatTail]
    have h1 : (2 : ℝ) ^ N * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N) = 1 / 2 := by
      calc (2 : ℝ) ^ N * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N)
          = (1 / 2 : ℝ) * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by ring
        _ = (1 / 2 : ℝ) * ((2 * (1 / 2 : ℝ)) ^ N) := by rw [← mul_pow]
        _ = 1 / 2 := by norm_num
    have hnn : 0 ≤ (2 : ℝ) ^ N * ((5 / 11 : ℝ) * (10 / 21 : ℝ) ^ N) := by positivity
    linarith
  rw [hrange_eq, hF_anti.measure_iInter hF_meas ⟨0, hF0_fin⟩]
  exact le_iInf hF_ge

private noncomputable def cFatDecode (x : ℝ) : ℕ → Bool :=
  @dite _ (x ∈ range cFatMap) (Classical.propDecidable _) (fun hx ↦ hx.choose)
    (fun _ ↦ fun _ ↦ false)

private lemma cFatDecode_cFatMap (σ : ℕ → Bool) : cFatDecode (cFatMap σ) = σ := by
  have hex : cFatMap σ ∈ range cFatMap := ⟨σ, rfl⟩
  unfold cFatDecode
  rw [dite_eq_left hex]
  exact injective_cFatMap hex.choose_spec

end SharedFatCantor

/-! ### 1. Remark 3.2(2) (`main.tex:256–258`) and Proposition 4.11 (`main.tex:576–580`)
    Counterexample for $3 \le m \le n$ -/

section HorizontalOctalCounterexample

private def octalDigitNat (b₁ b₂ b₃ : Bool) : ℕ :=
  (if b₁ then 4 else 0) + (if b₂ then 2 else 0) + (if b₃ then 1 else 0)

private def octalDigitReal (b₁ b₂ b₃ : Bool) : ℝ :=
  (if b₁ then 4 else 0) + (if b₂ then 2 else 0) + (if b₃ then 1 else 0)

private lemma octalDigitReal_eq_cast (b₁ b₂ b₃ : Bool) :
    octalDigitReal b₁ b₂ b₃ = (octalDigitNat b₁ b₂ b₃ : ℝ) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num [octalDigitReal, octalDigitNat]

private lemma octalDigitNat_lt (b₁ b₂ b₃ : Bool) : octalDigitNat b₁ b₂ b₃ < 8 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private lemma octalDigitNat_inj {b₁ b₂ b₃ c₁ c₂ c₃ : Bool}
    (h : octalDigitNat b₁ b₂ b₃ = octalDigitNat c₁ c₂ c₃) :
    (b₁, b₂, b₃) = (c₁, c₂, c₃) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;>
    simp [octalDigitNat] at h ⊢

private def octalOfFin8 (d : Fin 8) : Bool × Bool × Bool :=
  (decide (4 ≤ d.1), decide (2 ≤ d.1 % 4), decide (d.1 % 2 = 1))

private lemma octalDigitNat_octalOfFin8 (d : Fin 8) :
    octalDigitNat (octalOfFin8 d).1 (octalOfFin8 d).2.1 (octalOfFin8 d).2.2 = d.1 := by
  fin_cases d <;> decide

private def octalPrefixNat : ∀ K : ℕ, (Fin K → Bool × Bool × Bool) → ℕ
  | 0, _ => 0
  | K + 1, ω =>
      8 * octalPrefixNat K (fun i ↦ ω (Fin.castSucc i)) +
        octalDigitNat (ω (Fin.last K)).1 (ω (Fin.last K)).2.1 (ω (Fin.last K)).2.2

private lemma injective_octalPrefixNat :
    ∀ K : ℕ, Injective (octalPrefixNat K)
  | 0 => fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
  | K + 1 => fun ω₁ ω₂ h ↦ by
      simp only [octalPrefixNat] at h
      have hd₁ := octalDigitNat_lt (ω₁ (Fin.last K)).1 (ω₁ (Fin.last K)).2.1 (ω₁ (Fin.last K)).2.2
      have hd₂ := octalDigitNat_lt (ω₂ (Fin.last K)).1 (ω₂ (Fin.last K)).2.1 (ω₂ (Fin.last K)).2.2
      have hquot : octalPrefixNat K (fun i ↦ ω₁ (Fin.castSucc i)) =
          octalPrefixNat K (fun i ↦ ω₂ (Fin.castSucc i)) := by omega
      have hrem : octalDigitNat (ω₁ (Fin.last K)).1 (ω₁ (Fin.last K)).2.1 (ω₁ (Fin.last K)).2.2 =
          octalDigitNat (ω₂ (Fin.last K)).1 (ω₂ (Fin.last K)).2.1 (ω₂ (Fin.last K)).2.2 := by
        omega
      have hinit := injective_octalPrefixNat K hquot
      have hlast : ω₁ (Fin.last K) = ω₂ (Fin.last K) := by
        rcases h1 : ω₁ (Fin.last K) with ⟨a, b, c⟩
        rcases h2 : ω₂ (Fin.last K) with ⟨a', b', c'⟩
        simp only [h1, h2] at hrem
        simpa using octalDigitNat_inj hrem
      funext i
      exact Fin.lastCases hlast (fun j ↦ congrFun hinit j) i

private lemma surjective_octalPrefixNat :
    ∀ (K : ℕ) {j : ℕ}, j < 8 ^ K → ∃ ω : Fin K → Bool × Bool × Bool, octalPrefixNat K ω = j
  | 0, j, hj => ⟨fun i ↦ Fin.elim0 i, by simp at hj; simp [octalPrefixNat, hj]⟩
  | K + 1, j, hj => by
      rw [pow_succ] at hj
      obtain ⟨ω₀, hω₀⟩ := surjective_octalPrefixNat K (j := j / 8) (by omega)
      let d : Fin 8 := ⟨j % 8, by omega⟩
      let ω : Fin (K + 1) → Bool × Bool × Bool := Fin.snoc ω₀ (octalOfFin8 d)
      refine ⟨ω, ?_⟩
      simp only [octalPrefixNat, ω, Fin.snoc_castSucc, Fin.snoc_last, hω₀,
        octalDigitNat_octalOfFin8]
      dsimp [d]; omega

private lemma octalPrefixNat_div_eq_sum :
    ∀ (K : ℕ) (ω : Fin K → Bool × Bool × Bool),
      (octalPrefixNat K ω : ℝ) / (8 : ℝ) ^ K =
        ∑ i : Fin K, (octalDigitNat (ω i).1 (ω i).2.1 (ω i).2.2 : ℝ) * (1 / 8 : ℝ) ^ (i.1 + 1)
  | 0, _ => by simp [octalPrefixNat]
  | K + 1, ω => by
      have ih := octalPrefixNat_div_eq_sum K (fun i ↦ ω (Fin.castSucc i))
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, octalPrefixNat, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      have h8ne : (8 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
      have hsplit : (8 * (octalPrefixNat K (fun i ↦ ω (Fin.castSucc i)) : ℝ) +
          (octalDigitNat (ω (Fin.last K)).1 (ω (Fin.last K)).2.1 (ω (Fin.last K)).2.2 : ℝ)) /
            (8 : ℝ) ^ (K + 1) =
          (octalPrefixNat K (fun i ↦ ω (Fin.castSucc i)) : ℝ) / (8 : ℝ) ^ K +
            (octalDigitNat (ω (Fin.last K)).1 (ω (Fin.last K)).2.1 (ω (Fin.last K)).2.2 : ℝ) *
              (1 / 8 : ℝ) ^ (K + 1) := by
        rw [one_div, inv_pow, pow_succ]; field_simp [h8ne]
      rw [hsplit, ih]

private def octalSeriesTerm (q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) (k : ℕ) : ℝ :=
  (octalDigitNat (q.1 k) (q.2.1 k) (q.2.2 k) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)

private def octalTripleMap (q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) : ℝ :=
  ∑' k : ℕ, octalSeriesTerm q k

private lemma octalSeriesTerm_bounds (q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) (k : ℕ) :
    0 ≤ octalSeriesTerm q k ∧ octalSeriesTerm q k ≤ 7 * (1 / 8 : ℝ) ^ (k + 1) := by
  have hd : (octalDigitNat (q.1 k) (q.2.1 k) (q.2.2 k) : ℝ) ≤ 7 := by
    exact_mod_cast Nat.le_of_lt_succ (octalDigitNat_lt _ _ _)
  exact ⟨by dsimp [octalSeriesTerm]; positivity,
    mul_le_mul_of_nonneg_right hd (by positivity)⟩

private lemma summable_octalDom : Summable fun k : ℕ ↦ (7 : ℝ) * (1 / 8 : ℝ) ^ (k + 1) := by
  simp_rw [pow_succ', ← mul_assoc]
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).mul_left _

private lemma summable_octalSeriesTerm (q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) :
    Summable (octalSeriesTerm q) :=
  Summable.of_nonneg_of_le (fun k ↦ (octalSeriesTerm_bounds q k).1)
    (fun k ↦ (octalSeriesTerm_bounds q k).2) summable_octalDom

private lemma tsum_octalDom_shift (N : ℕ) :
    (∑' j : ℕ, (7 : ℝ) * (1 / 8 : ℝ) ^ (j + N + 1)) = (1 / 8 : ℝ) ^ N := by
  have h1 : (fun j : ℕ ↦ (7 : ℝ) * (1 / 8 : ℝ) ^ (j + N + 1)) =
      fun j ↦ ((7 : ℝ) * (1 / 8 : ℝ) ^ (N + 1)) * (1 / 8 : ℝ) ^ j := by
    ext j; rw [show j + N + 1 = (N + 1) + j by omega, pow_add]; ring
  rw [h1, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num), pow_succ']
  ring

private lemma continuous_octalTripleMap : Continuous octalTripleMap := by
  refine continuous_tsum (fun k ↦ ?_) summable_octalDom fun k q ↦ ?_
  · have hc1 : Continuous fun q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) ↦ q.1 k :=
      (continuous_apply k).comp continuous_fst
    have hc2 : Continuous fun q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) ↦ q.2.1 k :=
      (continuous_apply k).comp (continuous_fst.comp continuous_snd)
    have hc3 : Continuous fun q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) ↦ q.2.2 k :=
      (continuous_apply k).comp (continuous_snd.comp continuous_snd)
    have hfun : (fun q ↦ octalSeriesTerm q k) =
        (fun b : Bool × Bool × Bool ↦ octalDigitReal b.1 b.2.1 b.2.2 * (1 / 8 : ℝ) ^ (k + 1)) ∘
          fun q ↦ (q.1 k, q.2.1 k, q.2.2 k) := by
      ext q; simp [octalSeriesTerm, octalDigitReal_eq_cast]
    rw [hfun]
    exact continuous_of_discreteTopology.comp (hc1.prodMk (hc2.prodMk hc3))
  · rw [Real.norm_eq_abs, abs_of_nonneg (octalSeriesTerm_bounds q k).1]
    exact (octalSeriesTerm_bounds q k).2

private lemma octalTripleMap_mem_prefix_Icc (K : ℕ)
    (q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) :
    let ω : Fin K → Bool × Bool × Bool := fun i ↦ (q.1 i.1, q.2.1 i.1, q.2.2 i.1)
    octalTripleMap q ∈ Icc ((octalPrefixNat K ω : ℝ) / (8 : ℝ) ^ K)
      (((octalPrefixNat K ω : ℝ) + 1) / (8 : ℝ) ^ K) := by
  intro ω
  have hsplit := (summable_octalSeriesTerm q).sum_add_tsum_nat_add K
  rw [← Fin.sum_univ_eq_sum_range] at hsplit
  have hhead : (∑ i : Fin K, octalSeriesTerm q i.1) =
      (octalPrefixNat K ω : ℝ) / (8 : ℝ) ^ K := (octalPrefixNat_div_eq_sum K ω).symm
  have htail_nn : 0 ≤ ∑' j : ℕ, octalSeriesTerm q (j + K) :=
    tsum_nonneg fun j ↦ (octalSeriesTerm_bounds q (j + K)).1
  have htail_le : (∑' j : ℕ, octalSeriesTerm q (j + K)) ≤ (1 / 8 : ℝ) ^ K := by
    rw [← tsum_octalDom_shift K]
    exact ((summable_octalSeriesTerm q).comp_injective (add_left_injective K)).tsum_le_tsum
      (fun j ↦ (octalSeriesTerm_bounds q (j + K)).2)
      (summable_octalDom.comp_injective (add_left_injective K))
  have h8 : ((octalPrefixNat K ω : ℝ) + 1) / (8 : ℝ) ^ K =
      (octalPrefixNat K ω : ℝ) / (8 : ℝ) ^ K + (1 / 8 : ℝ) ^ K := by
    rw [add_div, one_div_pow]
  unfold octalTripleMap
  exact ⟨by linarith, by linarith⟩

private lemma range_octalTripleMap : range octalTripleMap = Icc (0 : ℝ) 1 := by
  have hsub : range octalTripleMap ⊆ Icc 0 1 := by
    rintro _ ⟨q, rfl⟩
    simpa [octalPrefixNat] using octalTripleMap_mem_prefix_Icc 0 q
  refine Subset.antisymm hsub fun y hy ↦ ?_
  rw [← (isCompact_range continuous_octalTripleMap).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK_lt⟩ := ((tendsto_order.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 8 : ℝ) < 1))).2
    ε hε).exists
  have h8_pos : (0 : ℝ) < (8 : ℝ) ^ K := by positivity
  let j : ℕ := min (8 ^ K - 1) ⌊y * (8 : ℝ) ^ K⌋₊
  have hj_lt : j < 8 ^ K := by
    have : 1 ≤ 8 ^ K := Nat.one_le_pow K 8 (by decide)
    omega
  obtain ⟨ω, hω⟩ := surjective_octalPrefixNat K hj_lt
  let q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) :=
    (fun k ↦ if hk : k < K then (ω ⟨k, hk⟩).1 else false,
     fun k ↦ if hk : k < K then (ω ⟨k, hk⟩).2.1 else false,
     fun k ↦ if hk : k < K then (ω ⟨k, hk⟩).2.2 else false)
  have hq_eq : octalTripleMap q = (j : ℝ) / (8 : ℝ) ^ K := by
    have hsplit := (summable_octalSeriesTerm q).sum_add_tsum_nat_add K
    rw [← Fin.sum_univ_eq_sum_range] at hsplit
    have hhead : (∑ i : Fin K, octalSeriesTerm q i.1) = (j : ℝ) / (8 : ℝ) ^ K := by
      rw [← hω, octalPrefixNat_div_eq_sum K ω]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [q, octalSeriesTerm, i.2]
    have htail0 : (∑' l : ℕ, octalSeriesTerm q (l + K)) = 0 := by
      simp_rw [show ∀ l : ℕ, octalSeriesTerm q (l + K) = (0 : ℝ) from
        fun l ↦ by simp [q, octalSeriesTerm, octalDigitNat, show ¬ l + K < K by omega]]
      exact tsum_zero
    unfold octalTripleMap; linarith
  have hj_lo : (j : ℝ) / (8 : ℝ) ^ K ≤ y := by
    rw [div_le_iff₀ h8_pos]
    have h1 : j ≤ ⌊y * (8 : ℝ) ^ K⌋₊ := min_le_right _ _
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (mul_nonneg hy.1 h8_pos.le))
  have hj_hi : y ≤ ((j : ℝ) + 1) / (8 : ℝ) ^ K := by
    rw [le_div_iff₀ h8_pos]
    by_cases hlt_fl : ⌊y * (8 : ℝ) ^ K⌋₊ < 8 ^ K
    · have hjeq : j = ⌊y * (8 : ℝ) ^ K⌋₊ := min_eq_right (by omega)
      rw [hjeq]; exact (Nat.lt_floor_add_one _).le
    · have h1 : 1 ≤ 8 ^ K := Nat.one_le_pow K 8 (by decide)
      have hjeq : j = 8 ^ K - 1 := min_eq_left (by omega)
      have hcast : (j : ℝ) + 1 = (8 : ℝ) ^ K := by
        rw [hjeq, Nat.cast_sub h1]; push_cast; ring
      rw [hcast]; exact mul_le_of_le_one_left h8_pos.le hy.2
  refine ⟨octalTripleMap q, ⟨q, rfl⟩, ?_⟩
  rw [hq_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  have h18 : (1 / 8 : ℝ) ^ K = 1 / (8 : ℝ) ^ K := one_div_pow 8 K
  linarith [show ((j : ℝ) + 1) / (8 : ℝ) ^ K - (j : ℝ) / (8 : ℝ) ^ K = 1 / (8 : ℝ) ^ K by ring]

private noncomputable def octalBox {m : ℕ} (hm3 : 3 ≤ m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | (∀ r : Fin 3, u.ofLp ⟨r.1, r.2.trans_le hm3⟩ ∈ range cFatMap) ∧
    ∀ i : Fin m, 3 ≤ i.1 → u.ofLp i ∈ Icc (0 : ℝ) 1}

private noncomputable def octalBoxFun {m : ℕ} (hm3 : 3 ≤ m)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  octalTripleMap
    (cFatDecode (u.ofLp ⟨0, by omega⟩),
     cFatDecode (u.ofLp ⟨1, by omega⟩),
     cFatDecode (u.ofLp ⟨2, by omega⟩))

private lemma octalBoxFun_diff_bounds {m : ℕ} (hm3 : 3 ≤ m)
    {u v : EuclideanSpace ℝ (Fin m)} (hu : u ∈ octalBox hm3) (hv : v ∈ octalBox hm3) :
    (|octalBoxFun hm3 u - octalBoxFun hm3 v| ≤ 2500 * ‖u - v‖ ^ 2) ∧
      ∀ K : ℕ, ‖u - v‖ < (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ K →
        |octalBoxFun hm3 u - octalBoxFun hm3 v| ≤
          (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ K * ‖u - v‖ ^ 2 := by
  obtain ⟨σ₀, hσ₀⟩ := hu.1 ⟨0, by decide⟩
  obtain ⟨σ₁, hσ₁⟩ := hu.1 ⟨1, by decide⟩
  obtain ⟨σ₂, hσ₂⟩ := hu.1 ⟨2, by decide⟩
  obtain ⟨τ₀, hτ₀⟩ := hv.1 ⟨0, by decide⟩
  obtain ⟨τ₁, hτ₁⟩ := hv.1 ⟨1, by decide⟩
  obtain ⟨τ₂, hτ₂⟩ := hv.1 ⟨2, by decide⟩
  let q₁ : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) := (σ₀, σ₁, σ₂)
  let q₂ : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) := (τ₀, τ₁, τ₂)
  have hfu : octalBoxFun hm3 u = octalTripleMap q₁ := by
    dsimp [octalBoxFun, q₁]
    rw [← hσ₀, ← hσ₁, ← hσ₂, cFatDecode_cFatMap, cFatDecode_cFatMap, cFatDecode_cFatMap]
  have hfv : octalBoxFun hm3 v = octalTripleMap q₂ := by
    dsimp [octalBoxFun, q₂]
    rw [← hτ₀, ← hτ₁, ← hτ₂, cFatDecode_cFatMap, cFatDecode_cFatMap, cFatDecode_cFatMap]
  rw [hfu, hfv]
  by_cases hq : q₁ = q₂
  · rw [hq, sub_self, abs_zero]
    exact ⟨by positivity, fun _ _ ↦ by positivity⟩
  · classical
    have hex : ∃ k : ℕ, (q₁.1 k, q₁.2.1 k, q₁.2.2 k) ≠ (q₂.1 k, q₂.2.1 k, q₂.2.2 k) := by
      by_contra hall; push Not at hall
      exact hq (Prod.ext (funext fun k ↦ (Prod.mk.inj (hall k)).1)
        (Prod.ext (funext fun k ↦ (Prod.mk.inj (Prod.mk.inj (hall k)).2).1)
          (funext fun k ↦ (Prod.mk.inj (Prod.mk.inj (hall k)).2).2)))
    let k : ℕ := Nat.find hex
    have hk_ne := Nat.find_spec hex
    have hk_eq' : ∀ i < k, (q₁.1 i, q₁.2.1 i, q₁.2.2 i) = (q₂.1 i, q₂.2.1 i, q₂.2.2 i) :=
      fun i hi ↦ not_not.1 (Nat.find_min hex hi)
    have hoct_le : |octalTripleMap q₁ - octalTripleMap q₂| ≤ (1 / 8 : ℝ) ^ k := by
      let ω : Fin k → Bool × Bool × Bool := fun i ↦ (q₁.1 i.1, q₁.2.1 i.1, q₁.2.2 i.1)
      have hω₂ : (fun i : Fin k ↦ (q₂.1 i.1, q₂.2.1 i.1, q₂.2.2 i.1)) = ω :=
        funext fun i ↦ (hk_eq' i.1 i.2).symm
      have hm1 := octalTripleMap_mem_prefix_Icc k q₁
      have hm2 := octalTripleMap_mem_prefix_Icc k q₂
      dsimp only at hm1 hm2
      rw [hω₂] at hm2
      have h18 : ((octalPrefixNat k ω : ℝ) + 1) / (8 : ℝ) ^ k -
          (octalPrefixNat k ω : ℝ) / (8 : ℝ) ^ k = (1 / 8 : ℝ) ^ k := by
        rw [one_div_pow]; ring
      exact abs_le.2 ⟨by linarith [hm1.1, hm2.2], by linarith [hm1.2, hm2.1]⟩
    have hnorm_ge : (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k ≤ ‖u - v‖ := by
      have hcoord : ∃ r : Fin 3,
          (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k ≤
            |u.ofLp ⟨r.1, r.2.trans_le hm3⟩ - v.ofLp ⟨r.1, r.2.trans_le hm3⟩| := by
        by_cases h0 : σ₀ k ≠ τ₀ k
        · refine ⟨⟨0, by decide⟩, ?_⟩
          rw [← hσ₀, ← hτ₀]
          exact cFatMap_sep_of_first_diff h0 fun i hi ↦ (Prod.mk.inj (hk_eq' i hi)).1
        · push Not at h0
          by_cases h1 : σ₁ k ≠ τ₁ k
          · refine ⟨⟨1, by decide⟩, ?_⟩
            rw [← hσ₁, ← hτ₁]
            exact cFatMap_sep_of_first_diff h1 fun i hi ↦
              (Prod.mk.inj (Prod.mk.inj (hk_eq' i hi)).2).1
          · push Not at h1
            have hk_ne' : (σ₀ k, σ₁ k, σ₂ k) ≠ (τ₀ k, τ₁ k, τ₂ k) := hk_ne
            have h2 : σ₂ k ≠ τ₂ k := fun h2 ↦ hk_ne' (by rw [h0, h1, h2])
            refine ⟨⟨2, by decide⟩, ?_⟩
            rw [← hσ₂, ← hτ₂]
            exact cFatMap_sep_of_first_diff h2 fun i hi ↦
              (Prod.mk.inj (Prod.mk.inj (hk_eq' i hi)).2).2
      obtain ⟨r, hr⟩ := hcoord
      have hp := PiLp.norm_apply_le (u - v) ⟨r.1, r.2.trans_le hm3⟩
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hp
      exact hr.trans hp
    have hkey : ∀ K : ℕ, K ≤ k →
        |octalTripleMap q₁ - octalTripleMap q₂| ≤
          (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ K * ‖u - v‖ ^ 2 := fun K hKk ↦ by
      have hsq_norm : ((5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k) ^ 2 ≤ ‖u - v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hpow_id : (1 / 8 : ℝ) ^ k =
          (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ k *
            ((5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k) ^ 2 := by
        rw [mul_pow, ← pow_mul (10 / 21 : ℝ) k 2, mul_comm k 2, pow_mul]
        have hbase : (441 / 800 : ℝ) ^ k * ((10 / 21 : ℝ) ^ 2) ^ k = (1 / 8 : ℝ) ^ k := by
          rw [← mul_pow]; congr 1; norm_num
        calc (1 / 8 : ℝ) ^ k = 1 * ((441 / 800 : ℝ) ^ k * ((10 / 21 : ℝ) ^ 2) ^ k) := by
              rw [hbase, one_mul]
          _ = ((231 / 5 : ℝ) ^ 2 * (5 / 231 : ℝ) ^ 2) *
                ((441 / 800 : ℝ) ^ k * ((10 / 21 : ℝ) ^ 2) ^ k) := by
              congr 1; norm_num
          _ = _ := by ring
      have hmono : (441 / 800 : ℝ) ^ k ≤ (441 / 800 : ℝ) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hKk
      calc |octalTripleMap q₁ - octalTripleMap q₂|
          ≤ (1 / 8 : ℝ) ^ k := hoct_le
        _ = (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ k *
              ((5 / 231 : ℝ) * (10 / 21 : ℝ) ^ k) ^ 2 := hpow_id
        _ ≤ (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ K * ‖u - v‖ ^ 2 := by gcongr
    refine ⟨?_, fun K hlt ↦ ?_⟩
    · have h0 := hkey 0 (Nat.zero_le k)
      rw [pow_zero, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (by norm_num : (231 / 5 : ℝ) ^ 2 ≤ 2500)
        (sq_nonneg _))
    · have hKk : K ≤ k := by
        by_contra! hgt
        have hpow_ge : (10 / 21 : ℝ) ^ K ≤ (10 / 21 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le
        have : (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ K ≤ ‖u - v‖ :=
          (mul_le_mul_of_nonneg_left hpow_ge (by norm_num)).trans hnorm_ge
        linarith
      exact hkey K hKk

private lemma continuousOn_octalBoxFun {m : ℕ} (hm3 : 3 ≤ m) :
    ContinuousOn (octalBoxFun hm3) (octalBox hm3) := by
  refine Metric.continuousOn_iff.2 fun u hu ε hε ↦ ?_
  refine ⟨min 1 (√(ε / 2501)), lt_min one_pos (Real.sqrt_pos.2 (by positivity)),
    fun v hv hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  rw [Real.dist_eq]
  have hsq : ‖v - u‖ ^ 2 ≤ ε / 2501 := by
    have hlt := hdist.trans_le (min_le_right _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2).trans_eq (Real.sq_sqrt (by positivity))
  have hb := (octalBoxFun_diff_bounds hm3 hv hu).1
  linarith [sq_nonneg ‖v - u‖]

private lemma isCompact_octalBox {m : ℕ} (hm3 : 3 ≤ m) : IsCompact (octalBox hm3) := by
  let param : ((ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) × (Fin m → Icc (0 : ℝ) 1) →
      EuclideanSpace ℝ (Fin m) :=
    fun p ↦ WithLp.toLp 2 fun i : Fin m ↦
      if i.1 = 0 then cFatMap p.1.1
      else if i.1 = 1 then cFatMap p.1.2.1
      else if i.1 = 2 then cFatMap p.1.2.2
      else (p.2 i).1
  have hcont : Continuous param :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      dsimp
      split_ifs
      · exact continuous_cFatMap.comp (continuous_fst.comp continuous_fst)
      · exact continuous_cFatMap.comp ((continuous_fst.comp continuous_snd).comp continuous_fst)
      · exact continuous_cFatMap.comp ((continuous_snd.comp continuous_snd).comp continuous_fst)
      · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have heq : octalBox hm3 = range param := by
    ext u; constructor
    · rintro ⟨h3, hrest⟩
      obtain ⟨σ₀, hσ₀⟩ := h3 ⟨0, by decide⟩
      obtain ⟨σ₁, hσ₁⟩ := h3 ⟨1, by decide⟩
      obtain ⟨σ₂, hσ₂⟩ := h3 ⟨2, by decide⟩
      let w : Fin m → Icc (0 : ℝ) 1 := fun i ↦
        if hi : 3 ≤ i.1 then ⟨u.ofLp i, hrest i hi⟩ else ⟨0, left_mem_Icc.2 zero_le_one⟩
      refine ⟨((σ₀, σ₁, σ₂), w), ?_⟩
      ext i; dsimp [param, w]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [ite_eq_left hi0, hi_eq, hσ₀]
      · by_cases hi1 : i.1 = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [ite_eq_right hi0, ite_eq_left hi1, hi_eq, hσ₁]
        · by_cases hi2 : i.1 = 2
          · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
            rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi2, hi_eq, hσ₂]
          · have hi3 : 3 ≤ i.1 := by omega
            simp [hi0, hi1, hi2, hi3]
    · rintro ⟨⟨⟨σ₀, σ₁, σ₂⟩, w⟩, rfl⟩
      refine ⟨fun r ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases r
        · exact ⟨σ₀, by simp [param]⟩
        · exact ⟨σ₁, by simp [param]⟩
        · exact ⟨σ₂, by simp [param]⟩
      · have h0 : i.1 ≠ 0 := by omega
        have h1 : i.1 ≠ 1 := by omega
        have h2 : i.1 ≠ 2 := by omega
        simp [param, h0, h1, h2]
  rw [heq]
  exact isCompact_range hcont

private lemma image_octalBoxFun {m : ℕ} (hm3 : 3 ≤ m) :
    octalBoxFun hm3 '' octalBox hm3 = Icc (0 : ℝ) 1 := by
  rw [← range_octalTripleMap]
  ext y; constructor
  · rintro ⟨u, _, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨⟨σ₀, σ₁, σ₂⟩, rfl⟩
    let u : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun i : Fin m ↦
        if i.1 = 0 then cFatMap σ₀
        else if i.1 = 1 then cFatMap σ₁
        else if i.1 = 2 then cFatMap σ₂
        else 0
    have hu : u ∈ octalBox hm3 := by
      refine ⟨fun r ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases r <;> [exact ⟨σ₀, by simp [u]⟩; exact ⟨σ₁, by simp [u]⟩; exact ⟨σ₂, by simp [u]⟩]
      · simp [u, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega,
          left_mem_Icc.2 zero_le_one]
    refine ⟨u, hu, ?_⟩
    dsimp [octalBoxFun, u]
    simp [cFatDecode_cFatMap]

private lemma volume_octalBox_pos {m : ℕ} (hm3 : 3 ≤ m) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin m))) (octalBox hm3) := by
  let s (i : Fin m) : Set ℝ :=
    if i.1 < 3 then range cFatMap else Icc (0 : ℝ) 1
  have hpi : ((@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' Set.pi Set.univ s :
      Set (EuclideanSpace ℝ (Fin m))) = octalBox hm3 := by
    ext u
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, octalBox, mem_ofPred, s]
    refine ⟨fun h ↦ ⟨fun r ↦ by simpa [r.2] using h ⟨r.1, r.2.trans_le hm3⟩,
      fun i hi ↦ by simpa [not_lt.2 hi] using h i⟩, fun ⟨h3, hrest⟩ i ↦ ?_⟩
    by_cases hlt : i.1 < 3
    · simpa [hlt] using h3 ⟨i.1, hlt⟩
    · simpa [hlt] using hrest i (not_lt.1 hlt)
  rw [← hpi, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by
      dsimp [s]; split_ifs
      · exact (isCompact_range continuous_cFatMap).isClosed.measurableSet
      · exact measurableSet_Icc).nullMeasurableSet, volume_pi_pi, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
  dsimp [s]; split_ifs
  · exact ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le volume_range_cFatMap_ge_half).ne'
  · rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact one_ne_zero

private lemma volume_octalBox_inter_preimage_closedBall_le {m : ℕ} (hm3 : 3 ≤ m)
    (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall c R) ≤ ENNReal.ofReal (2 * R) := by
  have hK_bound : ∀ K : ℕ,
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall c R) ≤
          ENNReal.ofReal (2 * R + 4 * (1 / 8 : ℝ) ^ K) := fun K ↦ by
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ K := by positivity
    let a_K : ℕ := ⌊(c - R) * (8 : ℝ) ^ K - 1⌋₊
    let M_K : ℕ := ⌈2 * R * (8 : ℝ) ^ K⌉₊ + 3
    let S_K : Finset (Fin K → Bool × Bool × Bool) :=
      Finset.univ.filter fun ω ↦ octalPrefixNat K ω ∈ Finset.Ico a_K (a_K + M_K)
    let cylCoord (ω : Fin K → Bool × Bool × Bool) (i : Fin m) : Set ℝ :=
      if i.1 = 0 then
        Icc (cFatLeftEnd K fun l ↦ (ω l).1) (cFatLeftEnd K (fun l ↦ (ω l).1) + cFatTail K)
      else if i.1 = 1 then
        Icc (cFatLeftEnd K fun l ↦ (ω l).2.1) (cFatLeftEnd K (fun l ↦ (ω l).2.1) + cFatTail K)
      else if i.1 = 2 then
        Icc (cFatLeftEnd K fun l ↦ (ω l).2.2) (cFatLeftEnd K (fun l ↦ (ω l).2.2) + cFatTail K)
      else Icc (0 : ℝ) 1
    let boxCyl (ω : Fin K → Bool × Bool × Bool) : Set (EuclideanSpace ℝ (Fin m)) :=
      (@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' Set.pi Set.univ (cylCoord ω)
    have hcov : octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall c R ⊆ ⋃ ω ∈ S_K, boxCyl ω := by
      rintro u ⟨hu, huB⟩
      obtain ⟨σ₀, hσ₀⟩ := hu.1 ⟨0, by decide⟩
      obtain ⟨σ₁, hσ₁⟩ := hu.1 ⟨1, by decide⟩
      obtain ⟨σ₂, hσ₂⟩ := hu.1 ⟨2, by decide⟩
      let q : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) := (σ₀, σ₁, σ₂)
      have hfu : octalBoxFun hm3 u = octalTripleMap q := by
        dsimp [octalBoxFun, q]
        rw [← hσ₀, ← hσ₁, ← hσ₂, cFatDecode_cFatMap, cFatDecode_cFatMap, cFatDecode_cFatMap]
      let ω : Fin K → Bool × Bool × Bool := fun l ↦ (σ₀ l.1, σ₁ l.1, σ₂ l.1)
      have hmem_oct : octalTripleMap q ∈ Icc ((octalPrefixNat K ω : ℝ) / (8 : ℝ) ^ K)
          (((octalPrefixNat K ω : ℝ) + 1) / (8 : ℝ) ^ K) :=
        octalTripleMap_mem_prefix_Icc K q
      have hmem_ball : octalTripleMap q ∈ Icc (c - R) (c + R) := by
        rw [← Real.closedBall_eq_Icc, ← hfu]; exact huB
      have hj_lo : (c - R) * (8 : ℝ) ^ K - 1 ≤ (octalPrefixNat K ω : ℝ) := by
        have := (le_div_iff₀ h8_pos).1 (hmem_ball.1.trans hmem_oct.2); linarith
      have hj_hi : (octalPrefixNat K ω : ℝ) ≤ (c + R) * (8 : ℝ) ^ K :=
        (div_le_iff₀ h8_pos).1 (hmem_oct.1.trans hmem_ball.2)
      have hω_SK : ω ∈ S_K := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.mem_Ico.2 ?_⟩
        have hceil : 2 * R * (8 : ℝ) ^ K ≤ (⌈2 * R * (8 : ℝ) ^ K⌉₊ : ℝ) := Nat.le_ceil _
        by_cases hpos : (c - R) * (8 : ℝ) ^ K - 1 ≤ 0
        · have ha0 : a_K = 0 := Nat.floor_eq_zero.2 (by linarith)
          rw [ha0, zero_add]
          refine ⟨Nat.zero_le _, ?_⟩
          exact_mod_cast (by
            dsimp [M_K]; push_cast; linarith : (octalPrefixNat K ω : ℝ) < (M_K : ℝ))
        · push Not at hpos
          have ha_le : (a_K : ℝ) ≤ (octalPrefixNat K ω : ℝ) :=
            (Nat.floor_le hpos.le).trans hj_lo
          have ha_lt : (c - R) * (8 : ℝ) ^ K - 1 < (a_K : ℝ) + 1 := Nat.lt_floor_add_one _
          refine ⟨by exact_mod_cast ha_le, ?_⟩
          exact_mod_cast (by dsimp [M_K]; push_cast; linarith :
            (octalPrefixNat K ω : ℝ) < ((a_K + M_K : ℕ) : ℝ))
      refine mem_biUnion hω_SK ?_
      simp only [boxCyl, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, cylCoord]
      intro i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [ite_eq_left hi0, hi_eq, ← hσ₀]
        exact cFatMap_mem_prefix_Icc K σ₀
      · by_cases hi1 : i.1 = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [ite_eq_right hi0, ite_eq_left hi1, hi_eq, ← hσ₁]
          exact cFatMap_mem_prefix_Icc K σ₁
        · by_cases hi2 : i.1 = 2
          · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
            rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi2, hi_eq, ← hσ₂]
            exact cFatMap_mem_prefix_Icc K σ₂
          · simp [hi0, hi1, hi2, hu.2 i (by omega)]
    have hvol_cyl : ∀ ω : Fin K → Bool × Bool × Bool,
        volume (boxCyl ω) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ K) := fun ω ↦ by
      rw [(PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
        (MeasurableSet.univ_pi fun i ↦ by
          dsimp [cylCoord]; split_ifs <;> exact measurableSet_Icc).nullMeasurableSet,
        volume_pi_pi]
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      let i2 : Fin m := ⟨2, by omega⟩
      let s3 : Finset (Fin m) := {i0, i1, i2}
      have hprod_eq : (∏ i : Fin m, volume (cylCoord ω i)) =
          ∏ i ∈ s3, volume (cylCoord ω i) := by
        refine (Finset.prod_subset (Finset.subset_univ s3) fun i _ hi ↦ ?_).symm
        have h0 : i.1 ≠ 0 := fun h ↦ hi (by have : i = i0 := Fin.ext h; simp [s3, this])
        have h1 : i.1 ≠ 1 := fun h ↦ hi (by have : i = i1 := Fin.ext h; simp [s3, this])
        have h2 : i.1 ≠ 2 := fun h ↦ hi (by have : i = i2 := Fin.ext h; simp [s3, this])
        simp [cylCoord, h0, h1, h2, Real.volume_Icc]
      have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hnot0 : i0 ∉ ({i1, i2} : Finset (Fin m)) := by simp [h01, h02]
      have hnot1 : i1 ∉ ({i2} : Finset (Fin m)) := by simp [h12]
      rw [hprod_eq]
      change ∏ i ∈ insert i0 (insert i1 {i2}), volume (cylCoord ω i) ≤ _
      rw [Finset.prod_insert hnot0, Finset.prod_insert hnot1, Finset.prod_singleton]
      have hv0 : volume (cylCoord ω i0) = ENNReal.ofReal (cFatTail K) := by
        simp [cylCoord, i0, Real.volume_Icc]
      have hv1 : volume (cylCoord ω i1) = ENNReal.ofReal (cFatTail K) := by
        simp [cylCoord, i1, Real.volume_Icc]
      have hv2 : volume (cylCoord ω i2) = ENNReal.ofReal (cFatTail K) := by
        simp [cylCoord, i2, Real.volume_Icc]
      rw [hv0, hv1, hv2, ← ENNReal.ofReal_mul (cFatTail_nonneg K),
        ← ENNReal.ofReal_mul (cFatTail_nonneg K)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := cFatTail_le_half_pow K
      calc cFatTail K * (cFatTail K * cFatTail K)
          = cFatTail K ^ 3 := by ring
        _ ≤ ((1 / 2 : ℝ) ^ K) ^ 3 := pow_le_pow_left₀ (cFatTail_nonneg K) hle 3
        _ = (1 / 8 : ℝ) ^ K := by rw [← pow_mul, mul_comm K 3, pow_mul]; norm_num
    have hcard_SK : (S_K.card : ℝ) ≤ 2 * R * (8 : ℝ) ^ K + 4 := by
      have himg_sub : S_K.image (octalPrefixNat K) ⊆ Finset.Ico a_K (a_K + M_K) := by
        intro j hj
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hj
        exact (Finset.mem_filter.1 hω).2
      have hcard_le : S_K.card ≤ M_K := by
        calc S_K.card = (S_K.image (octalPrefixNat K)).card :=
              (Finset.card_image_of_injective S_K (injective_octalPrefixNat K)).symm
          _ ≤ (Finset.Ico a_K (a_K + M_K)).card := Finset.card_le_card himg_sub
          _ = M_K := by simp
      have hceil_lt : (⌈2 * R * (8 : ℝ) ^ K⌉₊ : ℝ) < 2 * R * (8 : ℝ) ^ K + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hcast : (S_K.card : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast hcard_le
      dsimp [M_K] at hcast; push_cast at hcast; linarith
    calc volume (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall c R)
        ≤ volume (⋃ ω ∈ S_K, boxCyl ω) := measure_mono hcov
      _ ≤ ∑ ω ∈ S_K, volume (boxCyl ω) := measure_biUnion_finset_le S_K boxCyl
      _ ≤ ∑ _ω ∈ S_K, ENNReal.ofReal ((1 / 8 : ℝ) ^ K) :=
          Finset.sum_le_sum fun ω _ ↦ hvol_cyl ω
      _ = ENNReal.ofReal ((S_K.card : ℝ) * (1 / 8 : ℝ) ^ K) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((2 * R * (8 : ℝ) ^ K + 4) * (1 / 8 : ℝ) ^ K) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_SK (by positivity))
      _ = ENNReal.ofReal (2 * R + 4 * (1 / 8 : ℝ) ^ K) := by
          congr 1
          have hmul1 : (8 : ℝ) ^ K * (1 / 8 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
          calc (2 * R * (8 : ℝ) ^ K + 4) * (1 / 8 : ℝ) ^ K
              = 2 * R * ((8 : ℝ) ^ K * (1 / 8 : ℝ) ^ K) + 4 * (1 / 8 : ℝ) ^ K := by ring
            _ = 2 * R + 4 * (1 / 8 : ℝ) ^ K := by rw [hmul1, mul_one]
  have htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (2 * R + 4 * (1 / 8 : ℝ) ^ K))
      atTop (𝓝 (ENNReal.ofReal (2 * R))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 8 : ℝ) < 1)).const_mul 4)
  exact ge_of_tendsto' htend hK_bound

private lemma volume_octalBox_inter_preimage_eq_zero {m : ℕ} (hm3 : 3 ≤ m)
    {N : Set ℝ} (hN : volume N = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' N) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hε5_pos : volume N < (ε : ℝ≥0∞) / 5 := by
    rw [hN]; exact ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
  obtain ⟨U, hNU, hU_open, hU_vol⟩ := exists_isOpen_lt_of_lt N ((ε : ℝ≥0∞) / 5) hε5_pos
  have hrad_ex : ∀ x : ℝ, ∃ r : ℝ, x ∈ U → 0 < r ∧ r ≤ 1 ∧ closedBall x r ⊆ U := fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open x hx
      refine ⟨min 1 (δ / 2), fun _ ↦ ⟨lt_min one_pos (half_pos hδ), min_le_left _ _, ?_⟩⟩
      exact (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))).trans hball
    · exact ⟨1, fun h ↦ False.elim (hx h)⟩
  choose rad hrad_spec using hrad_ex
  have hrad_pos : ∀ x ∈ U, 0 < rad x := fun x hx ↦ (hrad_spec x hx).1
  have hrad_le1 : ∀ x ∈ U, rad x ≤ 1 := fun x hx ↦ (hrad_spec x hx).2.1
  have hrad_sub : ∀ x ∈ U, closedBall x (rad x) ⊆ U := fun x hx ↦ (hrad_spec x hx).2.2
  obtain ⟨I_set, hIU, hI_disj, hI_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall U _root_.id
      rad 1 (fun x hx ↦ hrad_le1 x hx) 5 (by norm_num)
  have hI_cnt : I_set.Countable :=
    (hI_disj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
      (fun _ _ ↦ isOpen_ball) (fun x hx ↦ ⟨x, mem_ball_self (hrad_pos x (hIU hx))⟩)
  have : Countable I_set := hI_cnt.to_subtype
  have hU_cov : U ⊆ ⋃ p : I_set, closedBall p.1 (5 * rad p.1) := fun x hx ↦ by
    obtain ⟨p, hpI, hball⟩ := hI_cov x hx
    exact mem_iUnion.2 ⟨⟨p, hpI⟩, hball (mem_closedBall_self (hrad_pos x hx).le)⟩
  have hpre_cov : octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' N ⊆
      ⋃ p : I_set, octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall p.1 (5 * rad p.1) := by
    intro u ⟨hu, huN⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hU_cov (hNU huN))
    exact mem_iUnion.2 ⟨p, hu, hp⟩
  have hterm : ∀ p : I_set,
      volume (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall p.1 (5 * rad p.1)) ≤
        5 * volume (closedBall p.1 (rad p.1)) := fun p ↦ by
    have hrp : 0 < rad p.1 := hrad_pos p.1 (hIU p.2)
    calc volume (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall p.1 (5 * rad p.1))
        ≤ ENNReal.ofReal (2 * (5 * rad p.1)) :=
          volume_octalBox_inter_preimage_closedBall_le hm3 p.1 (by positivity)
      _ = 5 * ENNReal.ofReal (2 * rad p.1) := by
          rw [show (2 * (5 * rad p.1) : ℝ) = 5 * (2 * rad p.1) by ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = 5 * volume (closedBall p.1 (rad p.1)) := by rw [Real.volume_closedBall]
  have hI_pair : Pairwise (Disjoint on fun p : I_set ↦ closedBall p.1 (rad p.1)) :=
    fun p₁ p₂ hne ↦ hI_disj p₁.2 p₂.2 (Subtype.coe_ne_coe.2 hne)
  have hI_sub_U : (⋃ p : I_set, closedBall p.1 (rad p.1)) ⊆ U :=
    iUnion_subset fun p ↦ hrad_sub p.1 (hIU p.2)
  calc volume (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' N)
      ≤ volume (⋃ p : I_set, octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall p.1 (5 * rad p.1)) :=
        measure_mono hpre_cov
    _ ≤ ∑' p : I_set,
          volume (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' closedBall p.1 (5 * rad p.1)) :=
        measure_iUnion_le _
    _ ≤ ∑' p : I_set, 5 * volume (closedBall p.1 (rad p.1)) := tsum_le_tsum hterm
    _ = 5 * ∑' p : I_set, volume (closedBall p.1 (rad p.1)) := ENNReal.tsum_mul_left
    _ = 5 * volume (⋃ p : I_set, closedBall p.1 (rad p.1)) := by
        rw [measure_iUnion hI_pair (fun _ ↦ measurableSet_closedBall)]
    _ ≤ 5 * volume U := by gcongr
    _ ≤ 5 * ((ε : ℝ≥0∞) / 5) := by gcongr
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- **Counterexample to the unrestricted Euclidean quadratic Sard bound (`main.tex:258`)**:
for every $m \ge 3$, there exist a compact subset $A \subseteq \mathbb{R}^m$ of positive Lebesgue
measure and a function $f : \mathbb{R}^m \to \mathbb{R}$ satisfying
$|f(x) - f(y)| \le 2500 \|x - y\|^2$ for all $x, y \in A$ such that $f(A) = [0, 1]$ and
$\mathcal{L}^1(f(A)) = 1$. -/
theorem exists_quadratic_bound_volume_image_pos {m : ℕ} (hm3 : 3 ≤ m) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → ℝ),
      IsCompact A ∧ 0 < volume A ∧
      (∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ 2500 * ‖x - y‖ ^ 2) ∧
      f '' A = Icc 0 1 ∧ volume (f '' A) = 1 := by
  refine ⟨octalBox hm3, octalBoxFun hm3, isCompact_octalBox hm3, volume_octalBox_pos hm3,
    fun x hx y hy ↦ (octalBoxFun_diff_bounds hm3 hx hy).1, image_octalBoxFun hm3, ?_⟩
  rw [image_octalBoxFun hm3, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- **Counterexample to Remark 3.2(2) (`main.tex:256–258`) and Proposition 4.11
(`main.tex:576–580`) for $3 \le m \le n$**: there exists a compact subset $G \subseteq \mathbb{P}^n$
that is simultaneously a horizontal $m\text{-}C^1$ graph, a horizontal $m$-Lipschitz graph, and
horizontally LG $m$-rectifiable with $0 < \mathcal{H}^m(G) < \infty$, yet satisfies
$P_t(G) = [0, 1]$ ($\mathcal{L}^1(P_t(G)) = 1$) and $\mathcal{H}^m(G \setminus P_t^{-1}(N)) \ne 0$
for every Lebesgue null set $N \subseteq \mathbb{R}$. -/
theorem exists_horizontalGraph_time_image_pos_and_not_null_cover {n m : ℕ}
    (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    ∃ G : Set (ParabolicSpace n),
      IsCompact G ∧
      IsHorizontalParabolicC1Graph n m G ∧
      IsHorizontalLipschitzGraph n m G ∧
      IsHorizontallyLGRectifiable n m G ∧
      0 < μH[(m : ℝ)] G ∧ μH[(m : ℝ)] G < ⊤ ∧
      ParabolicSpace.t '' G = Icc 0 1 ∧
      volume (ParabolicSpace.t '' G) = 1 ∧
      ∀ N : Set ℝ, volume N = 0 → μH[(m : ℝ)] (G \ {p | p.t ∈ N}) ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
  let emb_u (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if hj : j.1 < m then u.ofLp ⟨j.1, hj⟩ else 0
  let proj_u (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ x.ofLp (Fin.castLE hmn i)
  have hproj_emb : ∀ u, proj_u (emb_u u) = u := fun u ↦ by ext i; simp [proj_u, emb_u, i.2]
  have hcont_proj : Continuous (fun p : ParabolicSpace n ↦ proj_u p.x) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 _ (Fin.castLE hmn i)).comp continuous_x)
  let emb_LM : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ParabolicSpace n :=
    { toFun := fun u ↦ inlLM n (emb_u u)
      map_add' := fun u v ↦ by
        ext1
        · ext j; dsimp [emb_u]; split_ifs <;> simp
        · simp
      map_smul' := fun c u ↦ by
        ext1
        · ext j; dsimp [emb_u]; split_ifs <;> simp
        · simp }
  have hemb_iso : Isometry emb_LM := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq, ← map_sub, homNorm_def, dist_eq_norm]
    have ht0 : (emb_LM (u - v)).t = 0 := rfl
    rw [ht0, abs_zero, add_zero, ← Real.sqrt_sq (norm_nonneg (u - v))]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ j : Fin n, ‖(emb_u (u - v)).ofLp j‖ ^ 2) = _
    have hsupp : (∑ j : Fin n, ‖(emb_u (u - v)).ofLp j‖ ^ 2) =
        ∑ j ∈ Finset.univ.image (Fin.castLE hmn), ‖(emb_u (u - v)).ofLp j‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        by_cases hlt : j.1 < m
        · exact False.elim (hj (Finset.mem_image.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩))
        · simp [emb_u, hlt]).symm
    rw [hsupp, Finset.sum_image fun a _ b _ h ↦ Fin.castLE_injective hmn h]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [emb_u, i.2]
  let V : Submodule ℝ (ParabolicSpace n) := LinearMap.range emb_LM
  have hV_H : V ≤ horizontalHyperplane n := by
    rintro _ ⟨u, rfl⟩; exact inlLM_mem_horizontalHyperplane _
  have hdim_V : finrank ℝ V = m :=
    (LinearEquiv.ofInjective emb_LM hemb_iso.injective).finrank_eq.symm.trans
      finrank_euclideanSpace_fin
  have hhV : IsHorizontalPlane n m V := ⟨hm1, hmn, hV_H, hdim_V⟩
  let A : Set (ParabolicSpace n) := emb_LM '' octalBox hm3
  have hA_comp : IsCompact A := (isCompact_octalBox hm3).image hemb_iso.continuous
  let g : ParabolicSpace n → ParabolicSpace n :=
    fun p ↦ inrLM n (octalBoxFun hm3 (proj_u p.x))
  have hg_cont : ContinuousOn g A := by
    have hmaps : MapsTo (fun p : ParabolicSpace n ↦ proj_u p.x) A (octalBox hm3) := by
      rintro _ ⟨u, hu, rfl⟩; simpa [emb_LM, hproj_emb] using hu
    exact (inrLM n).continuous_of_finiteDimensional.comp_continuousOn
      ((continuousOn_octalBoxFun hm3).comp hcont_proj.continuousOn hmaps)
  have hgO : ∀ p ∈ A, g p ∈ orthCompl V := fun p _ ↦
    orthCompl_anti hV_H (by rw [orthCompl_horizontalHyperplane]; exact inrLM_mem_verticalAxis _)
  have hg_lip : IsParabolicLipschitzGraphFun V 50 A g := by
    refine isParabolicLipschitzGraphFun_iff.2 ⟨?_, hgO, ?_⟩
    · rintro _ ⟨u, _, rfl⟩; exact LinearMap.mem_range.2 ⟨u, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have hiso_norm : ‖u - v‖ = (emb_LM u - emb_LM v).homNorm := by
        rw [← dist_eq_norm, ← dist_eq, hemb_iso.dist_eq]
      rw [dist_eq, dist_eq, ← hiso_norm]
      dsimp [g, emb_LM]
      rw [hproj_emb, hproj_emb, ← map_sub, homNorm_def, inrLM_x, inrLM_t,
        norm_zero, zero_pow two_ne_zero, zero_add]
      have hquad := (octalBoxFun_diff_bounds hm3 hu hv).1
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 50 * ‖u - v‖)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow]
      linarith
  have hg_c1 : IsParabolicC1GraphFun V A g := by
    refine isParabolicC1GraphFun_iff.2 ⟨?_, hgO, fun _ ↦ 0, continuousOn_const, ?_⟩
    · rintro _ ⟨u, _, rfl⟩; exact LinearMap.mem_range.2 ⟨u, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hasParabolicDerivWithinAt_iff, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have htend0 : Tendsto (fun K : ℕ ↦ (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ K)
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (441 / 800 : ℝ) < 1)).const_mul ((231 / 5 : ℝ) ^ 2)
      obtain ⟨K, hK_lt⟩ := ((tendsto_order.1 htend0).2 (ε ^ 2 / 2) (by positivity)).exists
      let δ : ℝ := (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ K
      refine ⟨δ, by positivity, fun q hq hdist ↦ ?_⟩
      rcases hq with ⟨⟨v, hv, rfl⟩, hq_ne⟩
      have hiso_norm : ‖v - u‖ = (emb_LM v - emb_LM u).homNorm := by
        rw [← dist_eq_norm, ← dist_eq, hemb_iso.dist_eq]
      have huv_lt : ‖v - u‖ < δ := by rwa [hiso_norm, ← dist_eq]
      have hpos_d : 0 < (emb_LM v - emb_LM u).homNorm := homNorm_pos.2 (sub_ne_zero.2 hq_ne)
      have hrem :
          (g (emb_LM v) - g (emb_LM u) - evalParabolicDiff V 0 (emb_LM v - emb_LM u)).homNorm =
            √|octalBoxFun hm3 v - octalBoxFun hm3 u| := by
        have hev0 : evalParabolicDiff V 0 (emb_LM v - emb_LM u) = 0 := by ext <;> simp
        rw [hev0, sub_zero]
        dsimp [g, emb_LM]
        rw [hproj_emb, hproj_emb, ← map_sub, homNorm_def, inrLM_x, inrLM_t,
          norm_zero, zero_pow two_ne_zero, zero_add]
      have hbd := (octalBoxFun_diff_bounds hm3 hv hu).2 K huv_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (homNorm_nonneg _) (homNorm_nonneg _)),
        hrem, ← Real.sqrt_sq hpos_d.le, ← Real.sqrt_div (abs_nonneg _), ← hiso_norm]
      have hquot_lt : |octalBoxFun hm3 v - octalBoxFun hm3 u| / ‖v - u‖ ^ 2 < ε ^ 2 := by
        have hpos2 : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (hiso_norm ▸ hpos_d)
        have hdiv_le : |octalBoxFun hm3 v - octalBoxFun hm3 u| / ‖v - u‖ ^ 2 ≤
            (231 / 5 : ℝ) ^ 2 * (441 / 800 : ℝ) ^ K := (div_le_iff₀ hpos2).2 hbd
        linarith [sq_pos_of_pos hε]
      exact (Real.sqrt_lt_sqrt (by positivity) hquot_lt).trans_eq (Real.sqrt_sq hε.le)
  let G : Set (ParabolicSpace n) := parabolicGraph A g
  have hG_c1 : IsHorizontalParabolicC1Graph n m G :=
    isHorizontalParabolicC1Graph_iff.2 ⟨V, hhV, A, g, hg_c1, rfl⟩
  have hG_lipW : IsHorizontalLipschitzGraphWith n m 50 G :=
    isHorizontalLipschitzGraphWith_iff.2 ⟨by norm_num, V, hhV, A, g, hg_lip, rfl⟩
  have hG_lip : IsHorizontalLipschitzGraph n m G :=
    isHorizontalLipschitzGraph_iff.2 ⟨50, hG_lipW⟩
  have hG_lg : IsHorizontallyLGRectifiable n m G :=
    isHorizontallyParabolicRectifiable_iff.1 hG_lip.isHorizontallyParabolicRectifiable
  have hG_comp : IsCompact G := by
    have heq : G = (fun p ↦ p + g p) '' A := by ext p; simp [G, mem_parabolicGraph]
    rw [heq]; exact hA_comp.image_of_continuousOn (continuous_id.continuousOn.add hg_cont)
  have hG_lt_top : μH[(m : ℝ)] G < ⊤ := by
    obtain ⟨R, hR⟩ := hG_comp.isBounded.subset_closedBall 0
    have hG_gen : IsLipschitzGraph n m G :=
      isLipschitzGraph_iff.2 ⟨50, isLipschitzGraphWith_iff_or.2 (Or.inl hG_lipW)⟩
    exact (measure_mono (subset_inter Subset.rfl hR)).trans_lt
      (hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG_gen 0 R)
  have hBox_pos_H : 0 < μH[(m : ℝ)] (octalBox hm3) := by
    rw [pos_iff_ne_zero, ne_eq, ← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact (volume_octalBox_pos hm3).ne'
  have hG_pos : 0 < μH[(m : ℝ)] G := by
    have hA_eq : μH[(m : ℝ)] A = μH[(m : ℝ)] (octalBox hm3) :=
      hemb_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m)) (octalBox hm3)
    have hle := hausdorffMeasure_le_parabolicGraph (Or.inl hhV) hg_lip Subset.rfl
    exact (hA_eq ▸ hBox_pos_H).trans_le hle
  have htG : ParabolicSpace.t '' G = Icc 0 1 := by
    rw [← image_octalBoxFun hm3]
    ext y; simp only [G, mem_image, mem_parabolicGraph]
    constructor
    · rintro ⟨_, ⟨p, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp [g, emb_LM, hproj_emb]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨emb_LM u + g (emb_LM u), ⟨emb_LM u, ⟨u, hu, rfl⟩, rfl⟩,
        by simp [g, emb_LM, hproj_emb]⟩
  have hvol_tG : volume (ParabolicSpace.t '' G) = 1 := by
    rw [htG, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hnot_null : ∀ N : Set ℝ, volume N = 0 → μH[(m : ℝ)] (G \ {p | p.t ∈ N}) ≠ 0 := by
    intro N hN hzero
    let B_N : Set (ParabolicSpace n) := emb_LM '' (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' N)
    have hBN_vol0 := volume_octalBox_inter_preimage_eq_zero hm3 hN
    have hBN_H0 : μH[(m : ℝ)] B_N = 0 := by
      rw [hemb_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
      have hsmul := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure m)
        (octalBox hm3 ∩ octalBoxFun hm3 ⁻¹' N))
      rw [hBN_vol0, smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at hsmul
      exact hsmul.resolve_left (EuclideanSpace.volume_ball_div_two_pow_ne_zero m)
    have hGN_sub : G ∩ {p | p.t ∈ N} ⊆ parabolicGraph B_N g := by
      rintro q ⟨hqG, hqN⟩
      rw [mem_parabolicGraph] at hqG ⊢
      rcases hqG with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hut : octalBoxFun hm3 u ∈ N := by simpa [g, emb_LM, hproj_emb] using hqN
      exact ⟨emb_LM u, ⟨u, ⟨hu, hut⟩, rfl⟩, rfl⟩
    have hBN_sub : B_N ⊆ A := image_mono inter_subset_left
    have hGN_0 : μH[(m : ℝ)] (G ∩ {p | p.t ∈ N}) = 0 :=
      nonpos_iff_eq_zero.1 (((measure_mono hGN_sub).trans
        (hausdorffMeasure_parabolicGraph_le (Or.inl hhV) hg_lip hBN_sub)).trans_eq
        (by rw [hBN_H0, mul_zero]))
    have hG_cov : G ⊆ (G \ {p | p.t ∈ N}) ∪ (G ∩ {p | p.t ∈ N}) := fun p hp ↦ by
      by_cases hpN : p.t ∈ N <;> [exact Or.inr ⟨hp, hpN⟩; exact Or.inl ⟨hp, hpN⟩]
    have hG_0 : μH[(m : ℝ)] G = 0 :=
      nonpos_iff_eq_zero.1 (((measure_mono hG_cov).trans (measure_union_le _ _)).trans_eq
        (by rw [hzero, hGN_0, add_zero]))
    exact hG_pos.ne' hG_0
  exact ⟨G, hG_comp, hG_c1, hG_lip, hG_lg, hG_pos, hG_lt_top, htG, hvol_tG, hnot_null⟩

/-- **Explicit universal refutation of Remark 3.2(2) (`main.tex:256–258`) for $3 \le m \le n$**:
it is not the case that every horizontal $m$-Lipschitz graph $G \subseteq \mathbb{P}^n$ has
$\mathcal{L}^1(P_t(G)) = 0$. -/
theorem not_forall_volume_image_t_eq_zero_of_three_le {n m : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    ¬ (∀ G : Set (ParabolicSpace n),
      IsHorizontalLipschitzGraph n m G → volume (ParabolicSpace.t '' G) = 0) := by
  intro hall
  obtain ⟨G, _, _, hG_lip, _, _, _, _, hvol1, _⟩ :=
    exists_horizontalGraph_time_image_pos_and_not_null_cover hm3 hmn
  exact one_ne_zero (hvol1.symm.trans (hall G hG_lip))

/-- **Explicit universal refutation of Proposition 4.11 (`main.tex:576–580`)
for $3 \le m \le n$**: it is not the case that every horizontally LG $m$-rectifiable set
$E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ admits a Lebesgue null set
$N \subseteq \mathbb{R}$ with $\mathcal{H}^m(E \setminus P_t^{-1}(N)) = 0$. -/
theorem not_forall_exists_null_time_set_of_three_le {n m : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    ¬ (∀ E : Set (ParabolicSpace n),
      IsHorizontallyLGRectifiable n m E → μH[(m : ℝ)] E < ⊤ →
        ∃ N : Set ℝ, volume N = 0 ∧ μH[(m : ℝ)] (E \ {p | p.t ∈ N}) = 0) := by
  intro hall
  obtain ⟨G, _, _, _, hG_lg, _, hG_fin, _, _, hnot⟩ :=
    exists_horizontalGraph_time_image_pos_and_not_null_cover hm3 hmn
  obtain ⟨N, hN0, hGN0⟩ := hall G hG_lg hG_fin
  exact hnot N hN0 hGN0

/-- **Standing-hypothesis non-vacuity witness for $3 \le m \le n$**: in $\mathbb{P}^3$ ($n = 3$,
$m = 3$), there exists a compact horizontal $3$-Lipschitz graph $G$ with $0 < \mathcal{H}^3(G) <
\infty$ and $\mathcal{L}^1(P_t(G)) = 1$. -/
theorem nonvacuous_horizontalGraph_three_le :
    ∃ (n m : ℕ) (G : Set (ParabolicSpace n)),
      3 ≤ m ∧ m ≤ n ∧ IsCompact G ∧ IsHorizontalLipschitzGraph n m G ∧
      0 < μH[(m : ℝ)] G ∧ μH[(m : ℝ)] G < ⊤ ∧ volume (ParabolicSpace.t '' G) = 1 := by
  obtain ⟨G, hcomp, _, hlip, _, hpos, hfin, _, hvol1, _⟩ :=
    exists_horizontalGraph_time_image_pos_and_not_null_cover (n := 3) (m := 3) le_rfl le_rfl
  exact ⟨3, 3, G, le_rfl, le_rfl, hcomp, hlip, hpos, hfin, hvol1⟩

end HorizontalOctalCounterexample


end

end ParabolicSpace

end Papers.arxiv_2103_16401
