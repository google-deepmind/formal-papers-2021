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

public import Papers.arxiv_2103_16401.MetricRectifiability

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Horizontal Lipschitz Graph with Uncountable Cantor Temporal Projection (Example 8.5)

This module formalizes Example 8.5 (`\label{ex2}`, lines 1154–1169) of Section 8
(`\label{example}`) in Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent
measures* (`arXiv:2103.16401v4`):

* `ParabolicSpace.exists_compact_horizontallyParabolicRectifiable_lipschitzGraph_uncountable_t`:
  for $1 \le m \le n$, there exists a compact horizontally parabolic $m$-rectifiable horizontal
  $m$-Lipschitz graph $G \subseteq \mathbb{P}^n$ with $0 < \mathcal{H}^m(G) < \infty$ whose
  projection onto the $t$-axis is a compact uncountable Cantor set (homeomorphic to
  $\{0, 1\}^{\mathbb{N}}$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

section Example8_5

private def fatWeight (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)

private def thinWeight (k : ℕ) : ℝ := (1 / 256 : ℝ) ^ (k + 1)

private def fatTailLen (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ N

private def thinTailLen (N : ℕ) : ℝ :=
  (1 / 255 : ℝ) * (1 / 256 : ℝ) ^ N

private lemma fatWeight_nonneg (k : ℕ) : 0 ≤ fatWeight k := by dsimp [fatWeight]; positivity
private lemma thinWeight_nonneg (k : ℕ) : 0 ≤ thinWeight k := by dsimp [thinWeight]; positivity

private lemma summable_fatWeight : Summable fatWeight := by
  unfold fatWeight
  refine Summable.add ?_ ?_
  · simp_rw [pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
  · simp_rw [pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _

private lemma summable_thinWeight : Summable thinWeight := by
  unfold thinWeight; simp_rw [pow_succ']
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num)).mul_left _

private lemma tsum_fatWeight_shift (N : ℕ) :
    (∑' j : ℕ, fatWeight (j + N)) = fatTailLen N := by
  have h1 : (fun j : ℕ ↦ fatWeight (j + N)) =
      fun j ↦ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ j +
        ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (N + 1)) * (1 / 4 : ℝ) ^ j := by
    ext j; dsimp [fatWeight]
    rw [show j + N + 1 = (N + 1) + j by omega, pow_add, pow_add]; ring
  rw [h1, Summable.tsum_add
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _),
    tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
  dsimp [fatTailLen]; rw [pow_succ', pow_succ']; ring

private lemma tsum_thinWeight_shift (N : ℕ) :
    (∑' j : ℕ, thinWeight (j + N)) = thinTailLen N := by
  have h1 : (fun j : ℕ ↦ thinWeight (j + N)) =
      fun j ↦ (1 / 256 : ℝ) ^ (N + 1) * (1 / 256 : ℝ) ^ j := by
    ext j; dsimp [thinWeight]
    rw [show j + N + 1 = (N + 1) + j by omega, pow_add]
  rw [h1, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num)]
  dsimp [thinTailLen]; rw [pow_succ']; ring

private def fatCantorMap (σ : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if σ k then fatWeight k else 0

private def thinCantorMap (σ : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if σ k then thinWeight k else 0

private lemma summable_fatTerm (σ : ℕ → Bool) :
    Summable fun k : ℕ ↦ if σ k then fatWeight k else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact fatWeight_nonneg k; exact le_rfl])
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact fatWeight_nonneg k]) summable_fatWeight

private lemma summable_thinTerm (σ : ℕ → Bool) :
    Summable fun k : ℕ ↦ if σ k then thinWeight k else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact thinWeight_nonneg k; exact le_rfl])
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact thinWeight_nonneg k]) summable_thinWeight

private lemma continuous_fatCantorMap : Continuous fatCantorMap :=
  continuous_tsum
    (fun k ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then fatWeight k else 0)).comp (continuous_apply k))
    summable_fatWeight fun k σ ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by split_ifs <;> [exact fatWeight_nonneg k; exact le_rfl])]
      split_ifs <;> [exact le_rfl; exact fatWeight_nonneg k]

private lemma continuous_thinCantorMap : Continuous thinCantorMap :=
  continuous_tsum
    (fun k ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then thinWeight k else 0)).comp (continuous_apply k))
    summable_thinWeight fun k σ ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by split_ifs <;> [exact thinWeight_nonneg k; exact le_rfl])]
      split_ifs <;> [exact le_rfl; exact thinWeight_nonneg k]

private lemma fatCantorMap_mem_Icc (σ : ℕ → Bool) : fatCantorMap σ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun k ↦ by split_ifs <;> [exact fatWeight_nonneg k; exact le_rfl], ?_⟩
  have hle : fatCantorMap σ ≤ ∑' k : ℕ, fatWeight k :=
    (summable_fatTerm σ).tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact fatWeight_nonneg k]) summable_fatWeight
  have h0 := tsum_fatWeight_shift 0
  simp only [add_zero, fatTailLen, pow_zero] at h0
  linarith

private lemma thinCantorMap_mem_Icc (σ : ℕ → Bool) : thinCantorMap σ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun k ↦ by split_ifs <;> [exact thinWeight_nonneg k; exact le_rfl], ?_⟩
  have hle : thinCantorMap σ ≤ ∑' k : ℕ, thinWeight k :=
    (summable_thinTerm σ).tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact thinWeight_nonneg k]) summable_thinWeight
  have h0 := tsum_thinWeight_shift 0
  simp only [add_zero, thinTailLen, pow_zero] at h0
  linarith

private lemma cantor_sep_bounds {σ τ : ℕ → Bool} (hne : σ ≠ τ) :
    ∃ k : ℕ,
      (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k ≤ |fatCantorMap σ - fatCantorMap τ| ∧
      (1 / 258 : ℝ) * (1 / 256 : ℝ) ^ k ≤ |thinCantorMap σ - thinCantorMap τ| ∧
      |thinCantorMap σ - thinCantorMap τ| ≤ (1 / 255 : ℝ) * (1 / 256 : ℝ) ^ k := by
  classical
  have hex : ∃ j : ℕ, σ j ≠ τ j := Function.ne_iff.1 hne
  let k : ℕ := Nat.find hex
  have hk_ne : σ k ≠ τ k := Nat.find_spec hex
  have hk_eq : ∀ i < k, σ i = τ i := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
  refine ⟨k, ?_, ?_, ?_⟩
  · have hsplit_σ := (summable_fatTerm σ).sum_add_tsum_nat_add (k + 1)
    have hsplit_τ := (summable_fatTerm τ).sum_add_tsum_nat_add (k + 1)
    rw [Finset.sum_range_succ] at hsplit_σ hsplit_τ
    have hpre : (∑ i ∈ Finset.range k, if σ i then fatWeight i else 0) =
        ∑ i ∈ Finset.range k, if τ i then fatWeight i else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hk_eq i (Finset.mem_range.1 hi)]
    have htail_σ : 0 ≤ ∑' j : ℕ, (if σ (j + (k + 1)) then fatWeight (j + (k + 1)) else 0) ∧
        (∑' j : ℕ, if σ (j + (k + 1)) then fatWeight (j + (k + 1)) else 0) ≤
          fatTailLen (k + 1) := by
      refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact fatWeight_nonneg _; exact le_rfl], ?_⟩
      rw [← tsum_fatWeight_shift (k + 1)]
      exact ((summable_fatTerm σ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact fatWeight_nonneg _])
        (summable_fatWeight.comp_injective (add_left_injective (k + 1)))
    have htail_τ : 0 ≤ ∑' j : ℕ, (if τ (j + (k + 1)) then fatWeight (j + (k + 1)) else 0) ∧
        (∑' j : ℕ, if τ (j + (k + 1)) then fatWeight (j + (k + 1)) else 0) ≤
          fatTailLen (k + 1) := by
      refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact fatWeight_nonneg _; exact le_rfl], ?_⟩
      rw [← tsum_fatWeight_shift (k + 1)]
      exact ((summable_fatTerm τ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact fatWeight_nonneg _])
        (summable_fatWeight.comp_injective (add_left_injective (k + 1)))
    have hgap : fatWeight k - fatTailLen (k + 1) = (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k := by
      dsimp [fatWeight, fatTailLen]; rw [pow_succ', pow_succ']; ring
    have hdiff : fatCantorMap σ - fatCantorMap τ =
        ((if σ k then fatWeight k else 0) - (if τ k then fatWeight k else 0)) +
          ((∑' j : ℕ, if σ (j + (k + 1)) then fatWeight (j + (k + 1)) else 0) -
            (∑' j : ℕ, if τ (j + (k + 1)) then fatWeight (j + (k + 1)) else 0)) := by
      unfold fatCantorMap; linarith [hsplit_σ, hsplit_τ, hpre]
    rw [hdiff]
    cases hσk : σ k <;> cases hτk : τ k
    · exact False.elim (hk_ne (hσk.trans hτk.symm))
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
      exact le_trans (by linarith [htail_σ.2, htail_τ.1, hgap]) (neg_le_abs _)
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact le_trans (by linarith [htail_σ.1, htail_τ.2, hgap]) (le_abs_self _)
    · exact False.elim (hk_ne (hσk.trans hτk.symm))
  · have hsplit_σ := (summable_thinTerm σ).sum_add_tsum_nat_add (k + 1)
    have hsplit_τ := (summable_thinTerm τ).sum_add_tsum_nat_add (k + 1)
    rw [Finset.sum_range_succ] at hsplit_σ hsplit_τ
    have hpre : (∑ i ∈ Finset.range k, if σ i then thinWeight i else 0) =
        ∑ i ∈ Finset.range k, if τ i then thinWeight i else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hk_eq i (Finset.mem_range.1 hi)]
    have htail_σ : 0 ≤ ∑' j : ℕ, (if σ (j + (k + 1)) then thinWeight (j + (k + 1)) else 0) ∧
        (∑' j : ℕ, if σ (j + (k + 1)) then thinWeight (j + (k + 1)) else 0) ≤
          thinTailLen (k + 1) := by
      refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact thinWeight_nonneg _; exact le_rfl], ?_⟩
      rw [← tsum_thinWeight_shift (k + 1)]
      exact ((summable_thinTerm σ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact thinWeight_nonneg _])
        (summable_thinWeight.comp_injective (add_left_injective (k + 1)))
    have htail_τ : 0 ≤ ∑' j : ℕ, (if τ (j + (k + 1)) then thinWeight (j + (k + 1)) else 0) ∧
        (∑' j : ℕ, if τ (j + (k + 1)) then thinWeight (j + (k + 1)) else 0) ≤
          thinTailLen (k + 1) := by
      refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact thinWeight_nonneg _; exact le_rfl], ?_⟩
      rw [← tsum_thinWeight_shift (k + 1)]
      exact ((summable_thinTerm τ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact thinWeight_nonneg _])
        (summable_thinWeight.comp_injective (add_left_injective (k + 1)))
    have hgap : (1 / 258 : ℝ) * (1 / 256 : ℝ) ^ k ≤ thinWeight k - thinTailLen (k + 1) := by
      dsimp [thinWeight, thinTailLen]; rw [pow_succ']
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 256) k]
    have hdiff : thinCantorMap σ - thinCantorMap τ =
        ((if σ k then thinWeight k else 0) - (if τ k then thinWeight k else 0)) +
          ((∑' j : ℕ, if σ (j + (k + 1)) then thinWeight (j + (k + 1)) else 0) -
            (∑' j : ℕ, if τ (j + (k + 1)) then thinWeight (j + (k + 1)) else 0)) := by
      unfold thinCantorMap; linarith [hsplit_σ, hsplit_τ, hpre]
    rw [hdiff]
    cases hσk : σ k <;> cases hτk : τ k
    · exact False.elim (hk_ne (hσk.trans hτk.symm))
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
      exact le_trans (by linarith [htail_σ.2, htail_τ.1, hgap]) (neg_le_abs _)
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact le_trans (by linarith [htail_σ.1, htail_τ.2, hgap]) (le_abs_self _)
    · exact False.elim (hk_ne (hσk.trans hτk.symm))
  · have hsplit_σ := (summable_thinTerm σ).sum_add_tsum_nat_add k
    have hsplit_τ := (summable_thinTerm τ).sum_add_tsum_nat_add k
    have hpre : (∑ i ∈ Finset.range k, if σ i then thinWeight i else 0) =
        ∑ i ∈ Finset.range k, if τ i then thinWeight i else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hk_eq i (Finset.mem_range.1 hi)]
    have htail_σ : 0 ≤ ∑' j : ℕ, (if σ (j + k) then thinWeight (j + k) else 0) ∧
        (∑' j : ℕ, if σ (j + k) then thinWeight (j + k) else 0) ≤ thinTailLen k := by
      refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact thinWeight_nonneg _; exact le_rfl], ?_⟩
      rw [← tsum_thinWeight_shift k]
      exact ((summable_thinTerm σ).comp_injective (add_left_injective k)).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact thinWeight_nonneg _])
        (summable_thinWeight.comp_injective (add_left_injective k))
    have htail_τ : 0 ≤ ∑' j : ℕ, (if τ (j + k) then thinWeight (j + k) else 0) ∧
        (∑' j : ℕ, if τ (j + k) then thinWeight (j + k) else 0) ≤ thinTailLen k := by
      refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact thinWeight_nonneg _; exact le_rfl], ?_⟩
      rw [← tsum_thinWeight_shift k]
      exact ((summable_thinTerm τ).comp_injective (add_left_injective k)).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact thinWeight_nonneg _])
        (summable_thinWeight.comp_injective (add_left_injective k))
    have hdiff : thinCantorMap σ - thinCantorMap τ =
        (∑' j : ℕ, if σ (j + k) then thinWeight (j + k) else 0) -
          (∑' j : ℕ, if τ (j + k) then thinWeight (j + k) else 0) := by
      unfold thinCantorMap; linarith [hsplit_σ, hsplit_τ, hpre]
    rw [hdiff]
    exact abs_le.2 ⟨by dsimp [thinTailLen] at htail_σ htail_τ; linarith [htail_σ.1, htail_τ.2],
      by dsimp [thinTailLen] at htail_σ htail_τ; linarith [htail_σ.2, htail_τ.1]⟩

private lemma injective_fatCantorMap : Injective fatCantorMap := by
  intro σ τ h
  by_contra hne
  obtain ⟨k, hlo, _, _⟩ := cantor_sep_bounds hne
  rw [h, sub_self, abs_zero] at hlo
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) k]

private lemma injective_thinCantorMap : Injective thinCantorMap := by
  intro σ τ h
  by_contra hne
  obtain ⟨k, _, hlo, _⟩ := cantor_sep_bounds hne
  rw [h, sub_self, abs_zero] at hlo
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 256) k]

private lemma volume_range_fatCantorMap_ge_half :
    (1 / 2 : ℝ≥0∞) ≤ volume (range fatCantorMap) := by
  let leftEnd (N : ℕ) (ω : Fin N → Bool) : ℝ :=
    ∑ i : Fin N, if ω i then fatWeight i.1 else 0
  let F_level (N : ℕ) : Set ℝ :=
    ⋃ ω : Fin N → Bool, Icc (leftEnd N ω) (leftEnd N ω + fatTailLen N)
  have hcomp_range : IsCompact (range fatCantorMap) :=
    isCompact_range continuous_fatCantorMap
  have hrange_eq : range fatCantorMap = ⋂ N : ℕ, F_level N := by
    ext x; constructor
    · rintro ⟨σ, rfl⟩
      refine mem_iInter.2 fun N ↦ ?_
      let ω : Fin N → Bool := fun i ↦ σ i.1
      refine mem_iUnion.2 ⟨ω, ?_⟩
      have hsplit := (summable_fatTerm σ).sum_add_tsum_nat_add N
      rw [← Fin.sum_univ_eq_sum_range] at hsplit
      have htail_nn : 0 ≤ ∑' j : ℕ, (if σ (j + N) then fatWeight (j + N) else 0) :=
        tsum_nonneg fun j ↦ by split_ifs <;> [exact fatWeight_nonneg _; exact le_rfl]
      have htail_le : (∑' j : ℕ, if σ (j + N) then fatWeight (j + N) else 0) ≤ fatTailLen N := by
        rw [← tsum_fatWeight_shift N]
        exact ((summable_fatTerm σ).comp_injective (add_left_injective N)).tsum_le_tsum
          (fun j ↦ by split_ifs <;> [exact le_rfl; exact fatWeight_nonneg _])
          (summable_fatWeight.comp_injective (add_left_injective N))
      exact ⟨by unfold fatCantorMap; dsimp [leftEnd, ω]; linarith,
        by unfold fatCantorMap; dsimp [leftEnd, ω]; linarith⟩
    · intro hx
      rw [← hcomp_range.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have htend : Tendsto fatTailLen atTop (𝓝 0) := by
        unfold fatTailLen
        rw [show (0 : ℝ) = (1 / 2) * 0 + (1 / 6) * 0 by norm_num]
        exact Tendsto.add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (1 / 2))
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (by norm_num)).const_mul (1 / 6))
      obtain ⟨N, hN_lt⟩ := ((tendsto_order.1 htend).2 ε hε).exists
      obtain ⟨ω, hxω⟩ := mem_iUnion.1 (mem_iInter.1 hx N)
      let σ : ℕ → Bool := fun j ↦ if hj : j < N then ω ⟨j, hj⟩ else false
      have hσ_eq : fatCantorMap σ = leftEnd N ω := by
        have hsplit := (summable_fatTerm σ).sum_add_tsum_nat_add N
        have htail0 : (∑' j : ℕ, if σ (j + N) then fatWeight (j + N) else 0) = 0 := by
          simp_rw [show ∀ j : ℕ, (if σ (j + N) then fatWeight (j + N) else 0) = (0 : ℝ) from
            fun j ↦ by simp [σ, show ¬ j + N < N by omega]]
          exact tsum_zero
        have hsum_eq : (∑ i ∈ Finset.range N, if σ i then fatWeight i else 0) = leftEnd N ω := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [σ, i.2]
        unfold fatCantorMap; linarith
      refine ⟨fatCantorMap σ, ⟨σ, rfl⟩, ?_⟩
      rw [hσ_eq, Real.dist_eq, abs_of_nonneg (by linarith [hxω.1])]
      linarith [hxω.2]
  have hF_anti : Antitone F_level := by
    refine antitone_nat_of_succ_le fun N x hx ↦ ?_
    obtain ⟨ω, hxω⟩ := mem_iUnion.1 hx
    let ω₀ : Fin N → Bool := fun i ↦ ω (Fin.castSucc i)
    have hl_eq : leftEnd (N + 1) ω =
        leftEnd N ω₀ + (if ω (Fin.last N) then fatWeight N else 0) := by
      dsimp [leftEnd]; exact Fin.sum_univ_castSucc _
    have hlen_eq : fatWeight N + fatTailLen (N + 1) = fatTailLen N := by
      dsimp [fatWeight, fatTailLen]; rw [pow_succ', pow_succ']; ring
    refine mem_iUnion.2 ⟨ω₀, ?_, ?_⟩
    · rw [hl_eq] at hxω
      have hnn : 0 ≤ (if ω (Fin.last N) then fatWeight N else 0) := by
        split_ifs <;> [exact fatWeight_nonneg N; exact le_rfl]
      linarith [hxω.1]
    · rw [hl_eq] at hxω
      have hle : (if ω (Fin.last N) then fatWeight N else 0) ≤ fatWeight N := by
        split_ifs <;> [exact le_rfl; exact fatWeight_nonneg N]
      linarith [hxω.2, hlen_eq]
  have hF_meas : ∀ N, NullMeasurableSet (F_level N) volume := fun N ↦
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).nullMeasurableSet
  have hF0_fin : volume (F_level 0) ≠ ⊤ := by
    have hsub : F_level 0 ⊆ Icc 0 1 := by
      intro x hx; obtain ⟨ω, hxω⟩ := mem_iUnion.1 hx
      simp only [leftEnd, Finset.univ_eq_empty, Finset.sum_empty, zero_add, fatTailLen,
        pow_zero] at hxω
      exact ⟨hxω.1, hxω.2.trans (by norm_num)⟩
    exact ((measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hF_ge : ∀ N : ℕ, (1 / 2 : ℝ≥0∞) ≤ volume (F_level N) := fun N ↦ by
    have hdisj : Pairwise (Disjoint on fun ω : Fin N → Bool ↦
        Icc (leftEnd N ω) (leftEnd N ω + fatTailLen N)) := by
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
        fun j hj ↦ by
          by_contra hnej
          exact Nat.find_min hex_nat hj ⟨hj.trans hkN, hnej⟩
      have hρ_val : ∀ (ω : Fin N → Bool) (b : Bool),
          fatCantorMap (fun j ↦ if hj : j < N then ω ⟨j, hj⟩ else b) =
            leftEnd N ω + (if b then fatTailLen N else 0) := fun ω b ↦ by
        let σ := fun j ↦ if hj : j < N then ω ⟨j, hj⟩ else b
        have hsplit := (summable_fatTerm σ).sum_add_tsum_nat_add N
        have hsum_eq : (∑ i ∈ Finset.range N, if σ i then fatWeight i else 0) = leftEnd N ω := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [σ, i.2]
        have htail_eq : (∑' j : ℕ, if σ (j + N) then fatWeight (j + N) else 0) =
            if b then fatTailLen N else 0 := by
          have h1 : (fun j : ℕ ↦ if σ (j + N) then fatWeight (j + N) else 0) =
              fun j ↦ if b then fatWeight (j + N) else 0 := by
            ext j; simp [σ, show ¬ j + N < N by omega]
          rw [h1]; cases b <;> simp [tsum_fatWeight_shift N]
        change fatCantorMap σ = _
        unfold fatCantorMap; linarith
      have hsep_lt : ∀ (ωa ωb : Fin N → Bool),
          (∀ j (hj : j < k), ωa ⟨j, hj.trans hkN⟩ = ωb ⟨j, hj.trans hkN⟩) →
          ωa ⟨k, hkN⟩ = false → ωb ⟨k, hkN⟩ = true →
          leftEnd N ωa + fatTailLen N < leftEnd N ωb := by
        intro ωa ωb hpre_ab ha hb
        let σa : ℕ → Bool := fun j ↦ if hj : j < N then ωa ⟨j, hj⟩ else true
        let σb : ℕ → Bool := fun j ↦ if hj : j < N then ωb ⟨j, hj⟩ else false
        have hval_a : fatCantorMap σa = leftEnd N ωa + fatTailLen N := by
          simpa only [↓reduceIte] using hρ_val ωa true
        have hval_b : fatCantorMap σb = leftEnd N ωb := by
          simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hρ_val ωb false
        have hsa := (summable_fatTerm σa).sum_add_tsum_nat_add (k + 1)
        have hsb := (summable_fatTerm σb).sum_add_tsum_nat_add (k + 1)
        rw [Finset.sum_range_succ] at hsa hsb
        have hpre : (∑ i ∈ Finset.range k, if σa i then fatWeight i else 0) =
            ∑ i ∈ Finset.range k, if σb i then fatWeight i else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hik := Finset.mem_range.1 hi
            simp [σa, σb, hik.trans hkN, hpre_ab i hik]
        have hta : (∑' j : ℕ, if σa (j + (k + 1)) then fatWeight (j + (k + 1)) else 0) ≤
            fatTailLen (k + 1) := by
          rw [← tsum_fatWeight_shift (k + 1)]
          exact ((summable_fatTerm σa).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
            (fun j ↦ by split_ifs <;> [exact le_rfl; exact fatWeight_nonneg _])
            (summable_fatWeight.comp_injective (add_left_injective (k + 1)))
        have htb : 0 ≤ ∑' j : ℕ, if σb (j + (k + 1)) then fatWeight (j + (k + 1)) else 0 :=
          tsum_nonneg fun j ↦ by split_ifs <;> [exact fatWeight_nonneg _; exact le_rfl]
        have hgap : fatTailLen (k + 1) < fatWeight k := by
          have hg : fatWeight k - fatTailLen (k + 1) = (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k := by
            dsimp [fatWeight, fatTailLen]; rw [pow_succ', pow_succ']; ring
          linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) k]
        have hσak : σa k = false := by simp [σa, hkN, ha]
        have hσbk : σb k = true := by simp [σb, hkN, hb]
        unfold fatCantorMap at hval_a hval_b
        simp only [hσak, hσbk, Bool.false_eq_true, ↓reduceIte] at hsa hsb
        rw [← hval_a, ← hval_b]
        linarith
      cases hωk1 : ω₁ ⟨k, hkN⟩ <;> cases hωk2 : ω₂ ⟨k, hkN⟩
      · exact False.elim (hk_ne (hωk1.trans hωk2.symm))
      · linarith [hsep_lt ω₁ ω₂ hk_eq hωk1 hωk2, hx₁.2, hx₂.1]
      · linarith [hsep_lt ω₂ ω₁ (fun j hj ↦ (hk_eq j hj).symm) hωk2 hωk1, hx₂.2, hx₁.1]
      · exact False.elim (hk_ne (hωk1.trans hωk2.symm))
    rw [measure_iUnion hdisj fun _ ↦ measurableSet_Icc, tsum_fintype]
    have hterm : ∀ ω : Fin N → Bool,
        volume (Icc (leftEnd N ω) (leftEnd N ω + fatTailLen N)) = ENNReal.ofReal (fatTailLen N) :=
      fun ω ↦ by rw [Real.volume_Icc]; ring_nf
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2N : ((2 : ℝ≥0∞) ^ N) = ENNReal.ofReal ((2 : ℝ) ^ N) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [h2N, ← ENNReal.ofReal_mul (by positivity), hhalf]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [fatTailLen]
    have h1 : (2 : ℝ) ^ N * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N) = 1 / 2 := by
      calc (2 : ℝ) ^ N * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N)
          = (1 / 2 : ℝ) * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by ring
        _ = (1 / 2 : ℝ) * ((2 * (1 / 2 : ℝ)) ^ N) := by rw [← mul_pow]
        _ = 1 / 2 := by norm_num
    have h2 : 0 ≤ (2 : ℝ) ^ N * ((1 / 6 : ℝ) * (1 / 4 : ℝ) ^ N) := by positivity
    linarith
  rw [hrange_eq, hF_anti.measure_iInter hF_meas ⟨0, hF0_fin⟩]
  exact le_iInf hF_ge

private lemma not_countable_cantorSpace : ¬ Countable (ℕ → Bool) := by
  intro hcnt
  have : Nonempty (ℕ → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨f, hf_surj⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf_surj (fun k ↦ !(f k k))
  have hnn := congrFun hn n
  cases h : f n n <;> simp [h] at hnn

private noncomputable def cantorBridgeFun (x : ℝ) : ℝ :=
  @dite _ (x ∈ range fatCantorMap) (Classical.propDecidable _)
    (fun hx ↦ thinCantorMap hx.choose) (fun _ ↦ 0)

private lemma cantorBridgeFun_apply (σ : ℕ → Bool) :
    cantorBridgeFun (fatCantorMap σ) = thinCantorMap σ := by
  have hex : fatCantorMap σ ∈ range fatCantorMap := ⟨σ, rfl⟩
  unfold cantorBridgeFun
  rw [dite_eq_left hex, injective_fatCantorMap hex.choose_spec]

private lemma cantorBridgeFun_quartic {x y : ℝ}
    (hx : x ∈ range fatCantorMap) (hy : y ∈ range fatCantorMap) :
    |cantorBridgeFun x - cantorBridgeFun y| ≤ 82 * (x - y) ^ 4 := by
  obtain ⟨σ, rfl⟩ := hx
  obtain ⟨τ, rfl⟩ := hy
  rw [cantorBridgeFun_apply, cantorBridgeFun_apply]
  by_cases hne : σ = τ
  · subst hne; simp
  · obtain ⟨k, hfat_lo, _, hthin_hi⟩ := cantor_sep_bounds hne
    have hpow4 : ((1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k) ^ 4 ≤ (fatCantorMap σ - fatCantorMap τ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hfat_lo 4
      rwa [show |fatCantorMap σ - fatCantorMap τ| ^ 4 =
        (|fatCantorMap σ - fatCantorMap τ| ^ 2) ^ 2 by ring, sq_abs, ← pow_mul] at h1
    have h256 : ((1 / 4 : ℝ) ^ k) ^ 4 = (1 / 256 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 4, pow_mul]; norm_num
    have hcoef : (1 / 255 : ℝ) ≤ 82 * (1 / 12 : ℝ) ^ 4 := by norm_num
    calc |thinCantorMap σ - thinCantorMap τ|
        ≤ (1 / 255 : ℝ) * (1 / 256 : ℝ) ^ k := hthin_hi
      _ ≤ (82 * (1 / 12 : ℝ) ^ 4) * ((1 / 4 : ℝ) ^ k) ^ 4 := by
          rw [h256]; exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 82 * ((1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k) ^ 4 := by ring
      _ ≤ 82 * (fatCantorMap σ - fatCantorMap τ) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (by norm_num)

private lemma continuousOn_cantorBridgeFun :
    ContinuousOn cantorBridgeFun (range fatCantorMap) := by
  refine Metric.continuousOn_iff.2 fun x hx ε hε ↦ ?_
  refine ⟨min 1 ((ε / 83) ^ (1 / 4 : ℝ)), lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _),
    fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : |y - x| < (ε / 83) ^ (1 / 4 : ℝ) := hdist.trans_le (min_le_right _ _)
  have hpow : (y - x) ^ 4 ≤ ε / 83 := by
    have h2 : |y - x| ^ (4 : ℝ) ≤ ((ε / 83) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) h1.le (by positivity)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num), Real.rpow_one,
      Real.rpow_ofNat, show |y - x| ^ 4 = (|y - x| ^ 2) ^ 2 by ring, sq_abs] at h2
    linarith
  have hq := cantorBridgeFun_quartic hy hx
  nlinarith

/-- **Example 8.5 (`\label{ex2}`, `main.tex` lines 1154–1169)**: for $1 \le m \le n$, there exists a
compact horizontally parabolic $m$-rectifiable horizontal $m$-Lipschitz graph
$G \subseteq \mathbb{P}^n$ with $0 < \mathcal{H}^m(G) < \infty$ whose projection onto the $t$-axis
is a compact uncountable Cantor set (homeomorphic to $\{0, 1\}^{\mathbb{N}}$). -/
theorem exists_compact_horizontallyParabolicRectifiable_lipschitzGraph_uncountable_t
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ G : Set (ParabolicSpace n),
      IsCompact G ∧
      IsHorizontallyParabolicRectifiable n m G ∧
      IsHorizontalLipschitzGraph n m G ∧
      0 < μH[(m : ℝ)] G ∧ μH[(m : ℝ)] G < ⊤ ∧
      IsCompact (ParabolicSpace.t '' G) ∧
      Nonempty (↥(ParabolicSpace.t '' G) ≃ₜ (ℕ → Bool)) ∧
      ¬ (ParabolicSpace.t '' G).Countable := by
  let emb_u (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if hj : j.1 < m then u.ofLp ⟨j.1, hj⟩ else 0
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
  let Box_m : Set (EuclideanSpace ℝ (Fin m)) :=
    {u | u.ofLp ⟨0, hm1⟩ ∈ range fatCantorMap ∧
      ∀ i : Fin m, 0 < i.1 → u.ofLp i ∈ Icc (0 : ℝ) 1}
  have hBox_comp : IsCompact Box_m := by
    let param : (ℕ → Bool) × (Fin m → Icc (0 : ℝ) 1) → EuclideanSpace ℝ (Fin m) :=
      fun q ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then fatCantorMap q.1 else (q.2 i).1
    have hcont : Continuous param :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        dsimp
        split_ifs
        · exact continuous_fatCantorMap.comp continuous_fst
        · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
    have hBox_eq : Box_m = range param := by
      ext u; constructor
      · rintro ⟨⟨σ, hσ⟩, hrest⟩
        let w : Fin m → Icc (0 : ℝ) 1 := fun i ↦
          if hi : 0 < i.1 then ⟨u.ofLp i, hrest i hi⟩ else ⟨0, left_mem_Icc.2 zero_le_one⟩
        refine ⟨(σ, w), ?_⟩
        ext i; dsimp [param, w]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, hm1⟩ := Fin.ext hi0
          rw [ite_eq_left hi0, hi_eq, hσ]
        · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
          simp [hi0, hipos]
      · rintro ⟨⟨σ, w⟩, rfl⟩
        exact ⟨⟨σ, by simp [param]⟩, fun i hi ↦ by
          have hi0 : i.1 ≠ 0 := hi.ne'
          simp [param, hi0]⟩
    rw [hBox_eq]
    exact isCompact_range hcont
  let A : Set (ParabolicSpace n) := emb_LM '' Box_m
  have hA_comp : IsCompact A := hBox_comp.image hemb_iso.continuous
  let g : ParabolicSpace n → ParabolicSpace n :=
    fun p ↦ inrLM n (cantorBridgeFun (p.x.ofLp ⟨0, hm1.trans hmn⟩))
  have hm0 : 0 < m := hm1
  have hx0_emb : ∀ u : EuclideanSpace ℝ (Fin m),
      (emb_LM u).x.ofLp ⟨0, hm1.trans hmn⟩ = u.ofLp ⟨0, hm1⟩ := fun u ↦ by
    dsimp [emb_LM, emb_u]; simp [hm0]
  have hg_cont : ContinuousOn g A := by
    have hx0_maps : MapsTo (fun p : ParabolicSpace n ↦ p.x.ofLp ⟨0, hm1.trans hmn⟩)
        A (range fatCantorMap) := by
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [hx0_emb]; exact hu.1
    exact (inrLM n).continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_cantorBridgeFun.comp
        (((PiLp.continuous_apply 2 _ _).comp continuous_x).continuousOn) hx0_maps)
  have hg_lip : IsParabolicLipschitzGraphFun V 10 A g := by
    refine isParabolicLipschitzGraphFun_iff.2 ⟨?_,
      fun p _ ↦ orthCompl_anti hV_H
        (by rw [orthCompl_horizontalHyperplane]; exact inrLM_mem_verticalAxis _), ?_⟩
    · rintro _ ⟨u, _, rfl⟩; exact LinearMap.mem_range.2 ⟨u, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      dsimp only [g]
      rw [dist_eq, dist_eq, hx0_emb, hx0_emb, ← map_sub, homNorm_def, inrLM_x, inrLM_t, norm_zero,
        sq, mul_zero, zero_add]
      have hdiff_le1 : |u.ofLp ⟨0, hm1⟩ - v.ofLp ⟨0, hm1⟩| ≤ 1 := by
        obtain ⟨σ, hσ⟩ := hu.1; obtain ⟨τ, hτ⟩ := hv.1
        rw [← hσ, ← hτ]
        have h1 := fatCantorMap_mem_Icc σ; have h2 := fatCantorMap_mem_Icc τ
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hq4 := cantorBridgeFun_quartic hu.1 hv.1
      have hsq_le : |cantorBridgeFun (u.ofLp ⟨0, hm1⟩) - cantorBridgeFun (v.ofLp ⟨0, hm1⟩)| ≤
          (10 * (emb_LM u - emb_LM v).homNorm) ^ 2 := by
        have h42 : (u.ofLp ⟨0, hm1⟩ - v.ofLp ⟨0, hm1⟩) ^ 4 ≤
            (u.ofLp ⟨0, hm1⟩ - v.ofLp ⟨0, hm1⟩) ^ 2 := by
          have hsq1 : (u.ofLp ⟨0, hm1⟩ - v.ofLp ⟨0, hm1⟩) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hdiff_le1 2).trans_eq (one_pow 2)
          nlinarith [sq_nonneg (u.ofLp ⟨0, hm1⟩ - v.ofLp ⟨0, hm1⟩)]
        have hcoord : (u.ofLp ⟨0, hm1⟩ - v.ofLp ⟨0, hm1⟩) ^ 2 ≤ ‖u - v‖ ^ 2 := by
          have h1 := PiLp.norm_apply_le (u - v) ⟨0, hm1⟩
          rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
          exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
        have hiso_norm : ‖u - v‖ = (emb_LM u - emb_LM v).homNorm := by
          rw [← dist_eq_norm, ← dist_eq, hemb_iso.dist_eq]
        rw [mul_pow, ← hiso_norm]; nlinarith
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (homNorm_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le
  let G : Set (ParabolicSpace n) := parabolicGraph A g
  have hG_lipW : IsHorizontalLipschitzGraphWith n m 10 G :=
    isHorizontalLipschitzGraphWith_iff.2 ⟨by norm_num, V, hhV, A, g, hg_lip, rfl⟩
  have hG_lip : IsHorizontalLipschitzGraph n m G :=
    isHorizontalLipschitzGraph_iff.2 ⟨10, hG_lipW⟩
  have hG_rect : IsHorizontallyParabolicRectifiable n m G :=
    hG_lip.isHorizontallyParabolicRectifiable
  have hG_comp : IsCompact G := by
    have heq : G = (fun p ↦ p + g p) '' A := by ext p; simp [G, mem_parabolicGraph]
    rw [heq]
    exact hA_comp.image_of_continuousOn (continuous_id.continuousOn.add hg_cont)
  have hG_lt_top : μH[(m : ℝ)] G < ⊤ := by
    obtain ⟨R, hR⟩ := hG_comp.isBounded.subset_closedBall 0
    have hG_lip_gen : IsLipschitzGraph n m G :=
      isLipschitzGraph_iff.2 ⟨10, isLipschitzGraphWith_iff_or.2 (Or.inl hG_lipW)⟩
    exact (measure_mono (subset_inter Subset.rfl hR)).trans_lt
      (hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG_lip_gen 0 R)
  have hG_pos : 0 < μH[(m : ℝ)] G := by
    have hA_le_G : μH[(m : ℝ)] A ≤ μH[(m : ℝ)] G :=
      hausdorffMeasure_le_parabolicGraph (Or.inl hhV) hg_lip Subset.rfl
    have hBox_eq_A : μH[(m : ℝ)] Box_m = μH[(m : ℝ)] A :=
      (hemb_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m)) Box_m).symm
    have hBox_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))) Box_m := by
      let s (i : Fin m) : Set ℝ := if i.1 = 0 then range fatCantorMap else Icc (0 : ℝ) 1
      have hpi_eq : ((@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' Set.pi Set.univ s :
          Set (EuclideanSpace ℝ (Fin m))) = Box_m := by
        ext u
        simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Box_m, mem_ofPred, s]
        refine ⟨fun h ↦ ⟨by simpa using h ⟨0, hm1⟩, fun i hi ↦ by simpa [hi.ne'] using h i⟩,
          fun ⟨h0, hrest⟩ i ↦ ?_⟩
        by_cases hi0 : i.1 = 0
        · have : i = ⟨0, hm1⟩ := Fin.ext hi0
          subst this; simpa using h0
        · simpa [hi0] using hrest i (Nat.pos_of_ne_zero hi0)
      rw [← hpi_eq, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
        (MeasurableSet.univ_pi fun i ↦ by
          dsimp [s]; split_ifs
          · exact (isCompact_range continuous_fatCantorMap).isClosed.measurableSet
          · exact measurableSet_Icc).nullMeasurableSet, volume_pi_pi, pos_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
      dsimp [s]; split_ifs
      · exact ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le volume_range_fatCantorMap_ge_half).ne'
      · rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact one_ne_zero
    have hHm_pos : 0 < μH[(m : ℝ)] Box_m := by
      rw [pos_iff_ne_zero, ne_eq, ← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact hBox_pos.ne'
    exact (hBox_eq_A ▸ hHm_pos).trans_le hA_le_G
  have htG_eq : ParabolicSpace.t '' G = range thinCantorMap := by
    ext y; simp only [G, mem_image, mem_parabolicGraph]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := hu.1
      refine ⟨σ, ?_⟩
      have ht_emb : (emb_LM u).t = 0 := rfl
      dsimp only [g]
      rw [add_t, ht_emb, zero_add, inrLM_t, hx0_emb, ← hσ, cantorBridgeFun_apply]
    · rintro ⟨σ, rfl⟩
      let u₀ : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then fatCantorMap σ else 0
      have hu₀0 : u₀.ofLp ⟨0, hm1⟩ = fatCantorMap σ := by simp [u₀]
      have hu₀ : u₀ ∈ Box_m := ⟨⟨σ, hu₀0.symm⟩, fun i hi ↦ by
        simp [u₀, hi.ne', left_mem_Icc.2 zero_le_one]⟩
      refine ⟨emb_LM u₀ + g (emb_LM u₀), ⟨emb_LM u₀, ⟨u₀, hu₀, rfl⟩, rfl⟩, ?_⟩
      have ht_emb : (emb_LM u₀).t = 0 := rfl
      dsimp only [g]
      rw [add_t, ht_emb, zero_add, inrLM_t, hx0_emb, hu₀0, cantorBridgeFun_apply]
  have hhomeo : Nonempty (↥(ParabolicSpace.t '' G) ≃ₜ (ℕ → Bool)) := by
    rw [htG_eq]
    let f_cod : (ℕ → Bool) → ↥(range thinCantorMap) :=
      fun σ ↦ ⟨thinCantorMap σ, σ, rfl⟩
    have hf_cont : Continuous f_cod := continuous_thinCantorMap.subtype_mk _
    have hf_bij : Bijective f_cod :=
      ⟨fun σ τ h ↦ injective_thinCantorMap (congrArg Subtype.val h),
        fun ⟨_, σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩⟩
    let e := Equiv.ofBijective f_cod hf_bij
    have he_symm_cont : Continuous e.symm := by
      rw [continuous_iff_isClosed]
      intro C hC
      rw [← e.image_eq_preimage_symm]
      exact (hC.isCompact.image hf_cont).isClosed
    exact ⟨({ toEquiv := e, continuous_toFun := hf_cont, continuous_invFun := he_symm_cont } :
      (ℕ → Bool) ≃ₜ ↥(range thinCantorMap)).symm⟩
  have huncount : ¬ (ParabolicSpace.t '' G).Countable := by
    rw [htG_eq]
    intro hcnt
    have : Countable ↥(range thinCantorMap) := hcnt.to_subtype
    exact not_countable_cantorSpace
      (Function.Injective.countable (f := fun σ : ℕ → Bool ↦ (⟨thinCantorMap σ, σ, rfl⟩ :
        ↥(range thinCantorMap))) fun σ τ h ↦ injective_thinCantorMap (congrArg Subtype.val h))
  exact ⟨G, hG_comp, hG_rect, hG_lip, hG_pos, hG_lt_top, hG_comp.image continuous_t,
    hhomeo, huncount⟩

end Example8_5

end

end ParabolicSpace

end Papers.arxiv_2103_16401
