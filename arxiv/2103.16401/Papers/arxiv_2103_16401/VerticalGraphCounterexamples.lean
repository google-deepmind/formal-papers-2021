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

public import Papers.arxiv_2103_16401.HorizontalGraphCounterexamples

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Vertical Graph Counterexamples for Lemma 3.3 and Theorem 6.1

This module constructs the Cantor-type vertical parabolic $C^1$ / Lipschitz graph counterexample in
$\mathbb{P}^2$ ($n = 2, m = 2$) under standard Lean axioms for Lemma 3.3 (`\label{HVlm1}`,
`main.tex:263–271`) and Theorem 6.1 (`\label{eucpr}`, `main.tex:756–758`) in Pertti Mattila,
*Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`), documented
in `README.md#formalization-notes`:

* `ParabolicSpace.exists_verticalGraph_two_two_gt_euclideanDimH`,
* `ParabolicSpace.not_forall_euclideanDimH_le_sub_half_vertical`.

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


/-! ### 2. Lemma 3.3 (`\label{HVlm1}`, `main.tex:263–271`) and Theorem 6.1 (`\label{eucpr}`,
    `main.tex:756–758`) Counterexample in $\mathbb{P}^2$ ($n = 2, m = 2$) -/

section VerticalDimCounterexample

private def spatialWeight (k : ℕ) : ℝ := (9 / 20 : ℝ) ^ (k + 1)
private def spatialTail (N : ℕ) : ℝ := (9 / 11 : ℝ) * (9 / 20 : ℝ) ^ N

private lemma spatialWeight_nonneg (k : ℕ) : 0 ≤ spatialWeight k := by
  dsimp [spatialWeight]; positivity

private lemma summable_spatialWeight : Summable spatialWeight := by
  unfold spatialWeight; simp_rw [pow_succ']
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num)).mul_left _

private lemma tsum_spatialWeight_shift (N : ℕ) :
    (∑' j : ℕ, spatialWeight (j + N)) = spatialTail N := by
  have h1 : (fun j : ℕ ↦ spatialWeight (j + N)) =
      fun j ↦ (9 / 20 : ℝ) ^ (N + 1) * (9 / 20 : ℝ) ^ j := by
    ext j; dsimp [spatialWeight]
    rw [show j + N + 1 = (N + 1) + j by omega, pow_add]
  rw [h1, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num)]
  dsimp [spatialTail]; rw [pow_succ']; ring

private def spatialMap (σ : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if σ k then spatialWeight k else 0

private lemma summable_spatialTerm (σ : ℕ → Bool) :
    Summable fun k : ℕ ↦ if σ k then spatialWeight k else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact spatialWeight_nonneg k; exact le_rfl])
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact spatialWeight_nonneg k]) summable_spatialWeight

private lemma spatialMap_prefix_diff_le {σ τ : ℕ → Bool} {K : ℕ}
    (hpre : ∀ j < K, σ j = τ j) :
    |spatialMap σ - spatialMap τ| ≤ (9 / 20 : ℝ) ^ K := by
  have hs := (summable_spatialTerm σ).sum_add_tsum_nat_add K
  have ht := (summable_spatialTerm τ).sum_add_tsum_nat_add K
  have heq : (∑ j ∈ Finset.range K, if σ j then spatialWeight j else 0) =
      ∑ j ∈ Finset.range K, if τ j then spatialWeight j else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.1 hj)]
  have hts : 0 ≤ ∑' j : ℕ, (if σ (j + K) then spatialWeight (j + K) else 0) ∧
      (∑' j : ℕ, if σ (j + K) then spatialWeight (j + K) else 0) ≤ spatialTail K := by
    refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact spatialWeight_nonneg _; exact le_rfl], ?_⟩
    rw [← tsum_spatialWeight_shift K]
    exact ((summable_spatialTerm σ).comp_injective (add_left_injective K)).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact spatialWeight_nonneg _])
      (summable_spatialWeight.comp_injective (add_left_injective K))
  have htt : 0 ≤ ∑' j : ℕ, (if τ (j + K) then spatialWeight (j + K) else 0) ∧
      (∑' j : ℕ, if τ (j + K) then spatialWeight (j + K) else 0) ≤ spatialTail K := by
    refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact spatialWeight_nonneg _; exact le_rfl], ?_⟩
    rw [← tsum_spatialWeight_shift K]
    exact ((summable_spatialTerm τ).comp_injective (add_left_injective K)).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact spatialWeight_nonneg _])
      (summable_spatialWeight.comp_injective (add_left_injective K))
  have htail_le : spatialTail K ≤ (9 / 20 : ℝ) ^ K := by
    dsimp [spatialTail]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) K]
  have hdiff : spatialMap σ - spatialMap τ =
      (∑' j : ℕ, if σ (j + K) then spatialWeight (j + K) else 0) -
        (∑' j : ℕ, if τ (j + K) then spatialWeight (j + K) else 0) := by
    unfold spatialMap; linarith [hs, ht, heq]
  rw [hdiff]
  exact abs_le.2 ⟨by linarith [hts.1, htt.2], by linarith [hts.2, htt.1]⟩

private lemma spatialMap_sep_of_first_diff {σ τ : ℕ → Bool} {k : ℕ}
    (hk_ne : σ k ≠ τ k) (hk_eq : ∀ i < k, σ i = τ i) :
    (1 / 13 : ℝ) * (9 / 20 : ℝ) ^ k ≤ |spatialMap σ - spatialMap τ| := by
  have hs := (summable_spatialTerm σ).sum_add_tsum_nat_add (k + 1)
  have ht := (summable_spatialTerm τ).sum_add_tsum_nat_add (k + 1)
  rw [Finset.sum_range_succ] at hs ht
  have heq : (∑ i ∈ Finset.range k, if σ i then spatialWeight i else 0) =
      ∑ i ∈ Finset.range k, if τ i then spatialWeight i else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hk_eq i (Finset.mem_range.1 hi)]
  have hts : 0 ≤ ∑' j : ℕ, (if σ (j + (k + 1)) then spatialWeight (j + (k + 1)) else 0) ∧
      (∑' j : ℕ, if σ (j + (k + 1)) then spatialWeight (j + (k + 1)) else 0) ≤
        spatialTail (k + 1) := by
    refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact spatialWeight_nonneg _; exact le_rfl], ?_⟩
    rw [← tsum_spatialWeight_shift (k + 1)]
    exact ((summable_spatialTerm σ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact spatialWeight_nonneg _])
      (summable_spatialWeight.comp_injective (add_left_injective (k + 1)))
  have htt : 0 ≤ ∑' j : ℕ, (if τ (j + (k + 1)) then spatialWeight (j + (k + 1)) else 0) ∧
      (∑' j : ℕ, if τ (j + (k + 1)) then spatialWeight (j + (k + 1)) else 0) ≤
        spatialTail (k + 1) := by
    refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> [exact spatialWeight_nonneg _; exact le_rfl], ?_⟩
    rw [← tsum_spatialWeight_shift (k + 1)]
    exact ((summable_spatialTerm τ).comp_injective (add_left_injective (k + 1))).tsum_le_tsum
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact spatialWeight_nonneg _])
      (summable_spatialWeight.comp_injective (add_left_injective (k + 1)))
  have hgap : (1 / 13 : ℝ) * (9 / 20 : ℝ) ^ k ≤ spatialWeight k - spatialTail (k + 1) := by
    dsimp [spatialWeight, spatialTail]; rw [pow_succ']
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) k]
  have hdiff : spatialMap σ - spatialMap τ =
      ((if σ k then spatialWeight k else 0) - (if τ k then spatialWeight k else 0)) +
        ((∑' j : ℕ, if σ (j + (k + 1)) then spatialWeight (j + (k + 1)) else 0) -
          (∑' j : ℕ, if τ (j + (k + 1)) then spatialWeight (j + (k + 1)) else 0)) := by
    unfold spatialMap; linarith [hs, ht, heq]
  rw [hdiff]
  cases hσk : σ k <;> cases hτk : τ k
  · exact False.elim (hk_ne (hσk.trans hτk.symm))
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
    exact le_trans (by linarith [hts.2, htt.1, hgap]) (neg_le_abs _)
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact le_trans (by linarith [hts.1, htt.2, hgap]) (le_abs_self _)
  · exact False.elim (hk_ne (hσk.trans hτk.symm))

private lemma injective_spatialMap : Injective spatialMap := by
  classical
  intro σ τ h
  by_contra hne
  have hex : ∃ j : ℕ, σ j ≠ τ j := Function.ne_iff.1 hne
  let k := Nat.find hex
  have hlo := spatialMap_sep_of_first_diff (Nat.find_spec hex)
    (fun i hi ↦ not_not.1 (Nat.find_min hex hi))
  rw [h, sub_self, abs_zero] at hlo
  linarith [pow_pos (by norm_num : (0 : ℝ) < 9 / 20) k]

private def dyadicPrefixNat : ∀ K : ℕ, (Fin K → Bool) → ℕ
  | 0, _ => 0
  | K + 1, ω => 2 * dyadicPrefixNat K (fun i ↦ ω (Fin.castSucc i)) +
      if ω (Fin.last K) then 1 else 0

private lemma surjective_dyadicPrefixNat :
    ∀ (K : ℕ) {j : ℕ}, j < 2 ^ K → ∃ ω : Fin K → Bool, dyadicPrefixNat K ω = j
  | 0, j, hj => ⟨fun i ↦ Fin.elim0 i, by simp at hj; simp [dyadicPrefixNat, hj]⟩
  | K + 1, j, hj => by
      rw [pow_succ] at hj
      obtain ⟨ω₀, hω₀⟩ := surjective_dyadicPrefixNat K (j := j / 2) (by omega)
      let ω : Fin (K + 1) → Bool := Fin.snoc ω₀ (decide (j % 2 = 1))
      refine ⟨ω, ?_⟩
      simp only [dyadicPrefixNat, ω, Fin.snoc_castSucc, Fin.snoc_last, hω₀]
      by_cases hm : j % 2 = 1 <;> simp [hm] <;> omega

private def dyadicRealMap (σ : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if σ k then (1 / 2 : ℝ) ^ (k + 1) else 0

private lemma summable_dyadicDom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
  simp_rw [pow_succ']
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _

private lemma summable_dyadicTerm (σ : ℕ → Bool) :
    Summable fun k : ℕ ↦ if σ k then (1 / 2 : ℝ) ^ (k + 1) else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_dyadicDom

private lemma tsum_dyadicDom_shift (N : ℕ) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1)) = (1 / 2 : ℝ) ^ N := by
  have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N + 1)) =
      fun j ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ j := by
    ext j; rw [show j + N + 1 = (N + 1) + j by omega, pow_add]
  rw [h1, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num), pow_succ']
  ring

private lemma continuous_dyadicRealMap : Continuous dyadicRealMap :=
  continuous_tsum
    (fun k ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) ^ (k + 1) else 0)).comp (continuous_apply k))
    summable_dyadicDom fun k σ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
      split_ifs <;> [exact le_rfl; positivity]

private lemma dyadicPrefixNat_div_eq_sum :
    ∀ (K : ℕ) (ω : Fin K → Bool),
      (dyadicPrefixNat K ω : ℝ) / (2 : ℝ) ^ K =
        ∑ i : Fin K, if ω i then (1 / 2 : ℝ) ^ (i.1 + 1) else 0
  | 0, _ => by simp [dyadicPrefixNat]
  | K + 1, ω => by
      have ih := dyadicPrefixNat_div_eq_sum K (fun i ↦ ω (Fin.castSucc i))
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, dyadicPrefixNat, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      have h2ne : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
      cases hlast : ω (Fin.last K) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        Nat.cast_one]
      · rw [add_zero, add_zero, ← ih, pow_succ]; field_simp [h2ne]
      · rw [← ih, one_div_pow, pow_succ]; field_simp [h2ne]

private lemma range_dyadicRealMap : range dyadicRealMap = Icc (0 : ℝ) 1 := by
  have hsub : range dyadicRealMap ⊆ Icc 0 1 := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨tsum_nonneg fun k ↦ by split_ifs <;> positivity, ?_⟩
    have hle := (summable_dyadicTerm σ).tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_dyadicDom
    have h0 := tsum_dyadicDom_shift 0
    simp only [add_zero, pow_zero] at h0
    unfold dyadicRealMap; linarith
  refine Subset.antisymm hsub fun y hy ↦ ?_
  rw [← (isCompact_range continuous_dyadicRealMap).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK_lt⟩ := ((tendsto_order.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))).2
    ε hε).exists
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  let j : ℕ := min (2 ^ K - 1) ⌊y * (2 : ℝ) ^ K⌋₊
  have hj_lt : j < 2 ^ K := by
    have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    omega
  obtain ⟨ω, hω⟩ := surjective_dyadicPrefixNat K hj_lt
  let σ : ℕ → Bool := fun k ↦ if hk : k < K then ω ⟨k, hk⟩ else false
  have hσ_eq : dyadicRealMap σ = (j : ℝ) / (2 : ℝ) ^ K := by
    have hsplit := (summable_dyadicTerm σ).sum_add_tsum_nat_add K
    rw [← Fin.sum_univ_eq_sum_range] at hsplit
    have hhead : (∑ i : Fin K, if σ i.1 then (1 / 2 : ℝ) ^ (i.1 + 1) else 0) =
        (j : ℝ) / (2 : ℝ) ^ K := by
      rw [← hω, dyadicPrefixNat_div_eq_sum K ω]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [σ, i.2]
    have htail0 : (∑' l : ℕ, if σ (l + K) then (1 / 2 : ℝ) ^ (l + K + 1) else 0) = 0 := by
      simp_rw [show ∀ l : ℕ, (if σ (l + K) then (1 / 2 : ℝ) ^ (l + K + 1) else 0) = (0 : ℝ) from
        fun l ↦ by simp [σ, show ¬ l + K < K by omega]]
      exact tsum_zero
    unfold dyadicRealMap; linarith
  have hj_lo : (j : ℝ) / (2 : ℝ) ^ K ≤ y := by
    rw [div_le_iff₀ h2_pos]
    have h1 : j ≤ ⌊y * (2 : ℝ) ^ K⌋₊ := min_le_right _ _
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (mul_nonneg hy.1 h2_pos.le))
  have hj_hi : y ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ K := by
    rw [le_div_iff₀ h2_pos]
    by_cases hlt_fl : ⌊y * (2 : ℝ) ^ K⌋₊ < 2 ^ K
    · have hjeq : j = ⌊y * (2 : ℝ) ^ K⌋₊ := min_eq_right (by omega)
      rw [hjeq]; exact (Nat.lt_floor_add_one _).le
    · have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
      have hjeq : j = 2 ^ K - 1 := min_eq_left (by omega)
      have hcast : (j : ℝ) + 1 = (2 : ℝ) ^ K := by
        rw [hjeq, Nat.cast_sub h1]; push_cast; ring
      rw [hcast]; exact mul_le_of_le_one_left h2_pos.le hy.2
  refine ⟨dyadicRealMap σ, ⟨σ, rfl⟩, ?_⟩
  rw [hσ_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  have h12 : (1 / 2 : ℝ) ^ K = 1 / (2 : ℝ) ^ K := one_div_pow 2 K
  linarith [show ((j : ℝ) + 1) / (2 : ℝ) ^ K - (j : ℝ) / (2 : ℝ) ^ K = 1 / (2 : ℝ) ^ K by ring]

private lemma dyadicRealMap_holder_spatialMap (σ τ : ℕ → Bool) :
    |dyadicRealMap σ - dyadicRealMap τ| ≤ 8 * |spatialMap σ - spatialMap τ| ^ (4 / 5 : ℝ) := by
  by_cases hne : σ = τ
  · rw [hne, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  · classical
    have hex : ∃ j : ℕ, σ j ≠ τ j := Function.ne_iff.1 hne
    let k := Nat.find hex
    have hk_ne := Nat.find_spec hex
    have hk_eq : ∀ i < k, σ i = τ i := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
    have hsp_lo := spatialMap_sep_of_first_diff hk_ne hk_eq
    have hdy_hi : |dyadicRealMap σ - dyadicRealMap τ| ≤ (1 / 2 : ℝ) ^ k := by
      have hs := (summable_dyadicTerm σ).sum_add_tsum_nat_add k
      have ht := (summable_dyadicTerm τ).sum_add_tsum_nat_add k
      have hpre : (∑ i ∈ Finset.range k, if σ i then (1 / 2 : ℝ) ^ (i + 1) else 0) =
          ∑ i ∈ Finset.range k, if τ i then (1 / 2 : ℝ) ^ (i + 1) else 0 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hk_eq i (Finset.mem_range.1 hi)]
      have hts : 0 ≤ ∑' j : ℕ, (if σ (j + k) then (1 / 2 : ℝ) ^ (j + k + 1) else 0) ∧
          (∑' j : ℕ, if σ (j + k) then (1 / 2 : ℝ) ^ (j + k + 1) else 0) ≤ (1 / 2 : ℝ) ^ k := by
        refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> positivity, ?_⟩
        rw [← tsum_dyadicDom_shift k]
        exact ((summable_dyadicTerm σ).comp_injective (add_left_injective k)).tsum_le_tsum
          (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
          (summable_dyadicDom.comp_injective (add_left_injective k))
      have htt : 0 ≤ ∑' j : ℕ, (if τ (j + k) then (1 / 2 : ℝ) ^ (j + k + 1) else 0) ∧
          (∑' j : ℕ, if τ (j + k) then (1 / 2 : ℝ) ^ (j + k + 1) else 0) ≤ (1 / 2 : ℝ) ^ k := by
        refine ⟨tsum_nonneg fun j ↦ by split_ifs <;> positivity, ?_⟩
        rw [← tsum_dyadicDom_shift k]
        exact ((summable_dyadicTerm τ).comp_injective (add_left_injective k)).tsum_le_tsum
          (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
          (summable_dyadicDom.comp_injective (add_left_injective k))
      have hdiff : dyadicRealMap σ - dyadicRealMap τ =
          (∑' j : ℕ, if σ (j + k) then (1 / 2 : ℝ) ^ (j + k + 1) else 0) -
            (∑' j : ℕ, if τ (j + k) then (1 / 2 : ℝ) ^ (j + k + 1) else 0) := by
        unfold dyadicRealMap; linarith [hs, ht, hpre]
      rw [hdiff]
      exact abs_le.2 ⟨by linarith [hts.1, htt.2], by linarith [hts.2, htt.1]⟩
    have hpow5 : |dyadicRealMap σ - dyadicRealMap τ| ^ 5 ≤
        (8 : ℝ) ^ 5 * |spatialMap σ - spatialMap τ| ^ 4 := by
      have hbase_k : ((1 / 2 : ℝ) ^ k) ^ 5 ≤ ((9 / 20 : ℝ) ^ k) ^ 4 := by
        have h1 : ((1 / 2 : ℝ) ^ k) ^ 5 = ((1 / 2 : ℝ) ^ 5) ^ k := by
          rw [← pow_mul, mul_comm k 5, pow_mul]
        have h2 : ((9 / 20 : ℝ) ^ k) ^ 4 = ((9 / 20 : ℝ) ^ 4) ^ k := by
          rw [← pow_mul, mul_comm k 4, pow_mul]
        rw [h1, h2]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) k
      have hcoef : (1 : ℝ) ≤ (8 : ℝ) ^ 5 * (1 / 13 : ℝ) ^ 4 := by norm_num
      calc |dyadicRealMap σ - dyadicRealMap τ| ^ 5
          ≤ ((1 / 2 : ℝ) ^ k) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hdy_hi 5
        _ ≤ 1 * ((9 / 20 : ℝ) ^ k) ^ 4 := by rw [one_mul]; exact hbase_k
        _ ≤ ((8 : ℝ) ^ 5 * (1 / 13 : ℝ) ^ 4) * ((9 / 20 : ℝ) ^ k) ^ 4 :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (8 : ℝ) ^ 5 * ((1 / 13 : ℝ) * (9 / 20 : ℝ) ^ k) ^ 4 := by ring
        _ ≤ (8 : ℝ) ^ 5 * |spatialMap σ - spatialMap τ| ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsp_lo 4) (by positivity)
    have hrpow := Real.rpow_le_rpow (by positivity) hpow5 (by positivity : (0 : ℝ) ≤ 1 / 5)
    have hlhs : (|dyadicRealMap σ - dyadicRealMap τ| ^ 5) ^ (1 / 5 : ℝ) =
        |dyadicRealMap σ - dyadicRealMap τ| := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    have hrhs : ((8 : ℝ) ^ 5 * |spatialMap σ - spatialMap τ| ^ 4) ^ (1 / 5 : ℝ) =
        8 * |spatialMap σ - spatialMap τ| ^ (4 / 5 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (8 : ℝ) 5,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 4,
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    rwa [hlhs, hrhs] at hrpow

/-- **Counterexample to Lemma 3.3 (`\label{HVlm1}`, `main.tex:263–271`) and Theorem 6.1
(`\label{eucpr}`, `main.tex:756–758`) in $\mathbb{P}^2$ ($n = 2, m = 2$)**: there exists a compact
subset $G \subseteq \mathbb{P}^2$ that is simultaneously a vertical $2\text{-}C^1$ graph, a
vertical $2$-Lipschitz graph, and vertically parabolic $2$-rectifiable with
$0 < \mathcal{H}^2(G) < \infty$, yet satisfies $\dim_{\mathrm{H}, E}(G) > 3 / 2 = 2 - 1 / 2$. -/
theorem exists_verticalGraph_two_two_gt_euclideanDimH :
    ∃ G : Set (ParabolicSpace 2),
      IsCompact G ∧
      IsVerticalParabolicC1Graph 2 2 G ∧
      IsVerticalLipschitzGraph 2 2 G ∧
      IsVerticallyParabolicRectifiable 2 2 G ∧
      0 < μH[(2 : ℝ)] G ∧ μH[(2 : ℝ)] G < ⊤ ∧
      (3 / 2 : ℝ≥0∞) < euclideanDimH G := by
  let V : Submodule ℝ (ParabolicSpace 2) := verticalAxis 2
  have hvV : IsVerticalPlane 2 2 V :=
    isVerticalPlane_iff.2 ⟨le_rfl, by omega, le_rfl, finrank_verticalAxis 2⟩
  let A : Set (ParabolicSpace 2) := inrLM 2 '' range cFatMap
  have hA_comp : IsCompact A :=
    (isCompact_range continuous_cFatMap).image (inrLM 2).continuous_of_finiteDimensional
  let g_vec (τ : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦
      if i.1 = 0 then spatialMap (fun j ↦ τ (2 * j))
      else spatialMap (fun j ↦ τ (2 * j + 1))
  let g : ParabolicSpace 2 → ParabolicSpace 2 :=
    fun p ↦ inlLM 2 (g_vec (cFatDecode p.t))
  have hgO : ∀ p ∈ A, g p ∈ orthCompl V := fun p _ ↦ by
    rw [mem_orthCompl_iff]
    intro z hzV
    rw [inlLM_t, mul_zero, add_zero, mem_verticalAxis.1 hzV, inner_zero_left]
  have hg_diff_bounds : ∀ {τ₁ τ₂ : ℕ → Bool},
      ‖g_vec τ₁ - g_vec τ₂‖ ^ 2 ≤ 200 * |cFatMap τ₁ - cFatMap τ₂| ∧
      ∀ K : ℕ, |cFatMap τ₁ - cFatMap τ₂| < (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ (2 * K) →
        ‖g_vec τ₁ - g_vec τ₂‖ ^ 2 ≤
          200 * (35721 / 40000 : ℝ) ^ K * |cFatMap τ₁ - cFatMap τ₂| := by
    intro τ₁ τ₂
    by_cases hτ : τ₁ = τ₂
    · rw [hτ, sub_self, norm_zero, zero_pow two_ne_zero]
      exact ⟨by positivity, fun _ _ ↦ by positivity⟩
    · classical
      have hex : ∃ m : ℕ, τ₁ m ≠ τ₂ m := Function.ne_iff.1 hτ
      let m := Nat.find hex
      have hm_ne := Nat.find_spec hex
      have hm_eq : ∀ i < m, τ₁ i = τ₂ i := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
      let k : ℕ := m / 2
      have hm_le : m ≤ 2 * k + 1 := by omega
      have hfat_lo : (50 / 4851 : ℝ) * (100 / 441 : ℝ) ^ k ≤ |cFatMap τ₁ - cFatMap τ₂| := by
        have h1 := cFatMap_sep_of_first_diff hm_ne hm_eq
        have hpow_m : (10 / 21 : ℝ) ^ (2 * k + 1) ≤ (10 / 21 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le
        have hid : (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ (2 * k + 1) =
            (50 / 4851 : ℝ) * (100 / 441 : ℝ) ^ k := by
          rw [pow_succ, pow_mul]; norm_num; ring
        exact (hid ▸ mul_le_mul_of_nonneg_left hpow_m (by norm_num)).trans h1
      have hg0 : |spatialMap (fun j ↦ τ₁ (2 * j)) - spatialMap (fun j ↦ τ₂ (2 * j))| ≤
          (9 / 20 : ℝ) ^ k :=
        spatialMap_prefix_diff_le fun j hj ↦ hm_eq (2 * j) (by omega)
      have hg1 : |spatialMap (fun j ↦ τ₁ (2 * j + 1)) - spatialMap (fun j ↦ τ₂ (2 * j + 1))| ≤
          (9 / 20 : ℝ) ^ k :=
        spatialMap_prefix_diff_le fun j hj ↦ hm_eq (2 * j + 1) (by omega)
      have hvec_hi : ‖g_vec τ₁ - g_vec τ₂‖ ^ 2 ≤ 2 * (81 / 400 : ℝ) ^ k := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [g_vec, PiLp.sub_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
          Real.norm_eq_abs]
        have hs0 : |spatialMap (fun j ↦ τ₁ (2 * j)) - spatialMap (fun j ↦ τ₂ (2 * j))| ^ 2 ≤
            (81 / 400 : ℝ) ^ k := by
          refine (pow_le_pow_left₀ (abs_nonneg _) hg0 2).trans_eq ?_
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have hs1 : |spatialMap (fun j ↦ τ₁ (2 * j + 1)) -
            spatialMap (fun j ↦ τ₂ (2 * j + 1))| ^ 2 ≤ (81 / 400 : ℝ) ^ k := by
          refine (pow_le_pow_left₀ (abs_nonneg _) hg1 2).trans_eq ?_
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        linarith
      have hkey : ∀ K : ℕ, K ≤ k →
          ‖g_vec τ₁ - g_vec τ₂‖ ^ 2 ≤
            200 * (35721 / 40000 : ℝ) ^ K * |cFatMap τ₁ - cFatMap τ₂| := fun K hKk ↦ by
        have hpow_id : 2 * (81 / 400 : ℝ) ^ k =
            (4851 / 25 : ℝ) * (35721 / 40000 : ℝ) ^ k *
              ((50 / 4851 : ℝ) * (100 / 441 : ℝ) ^ k) := by
          have hbase : (35721 / 40000 : ℝ) ^ k * (100 / 441 : ℝ) ^ k = (81 / 400 : ℝ) ^ k := by
            rw [← mul_pow]; congr 1; norm_num
          calc 2 * (81 / 400 : ℝ) ^ k
              = 2 * ((35721 / 40000 : ℝ) ^ k * (100 / 441 : ℝ) ^ k) := by rw [hbase]
            _ = (4851 / 25 : ℝ) * (50 / 4851 : ℝ) *
                  ((35721 / 40000 : ℝ) ^ k * (100 / 441 : ℝ) ^ k) := by
                congr 1; norm_num
            _ = _ := by ring
        have hmono : (35721 / 40000 : ℝ) ^ k ≤ (35721 / 40000 : ℝ) ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hKk
        have hcoef : (4851 / 25 : ℝ) ≤ 200 := by norm_num
        calc ‖g_vec τ₁ - g_vec τ₂‖ ^ 2
            ≤ 2 * (81 / 400 : ℝ) ^ k := hvec_hi
          _ = (4851 / 25 : ℝ) * (35721 / 40000 : ℝ) ^ k *
                ((50 / 4851 : ℝ) * (100 / 441 : ℝ) ^ k) := hpow_id
          _ ≤ 200 * (35721 / 40000 : ℝ) ^ K * |cFatMap τ₁ - cFatMap τ₂| := by gcongr
      refine ⟨?_, fun K hlt ↦ ?_⟩
      · simpa using hkey 0 (Nat.zero_le k)
      · have hKk : K ≤ k := by
          by_contra! hgt
          have hm_lt : m < 2 * K := by omega
          have hpow_ge : (10 / 21 : ℝ) ^ (2 * K) ≤ (10 / 21 : ℝ) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_lt.le
          have hge := (mul_le_mul_of_nonneg_left hpow_ge (by norm_num)).trans
            (cFatMap_sep_of_first_diff hm_ne hm_eq)
          linarith
        exact hkey K hKk
  have hg_lip : IsParabolicLipschitzGraphFun V 15 A g := by
    refine isParabolicLipschitzGraphFun_iff.2 ⟨?_, hgO, ?_⟩
    · rintro _ ⟨_, _, rfl⟩; exact inrLM_mem_verticalAxis _
    · rintro _ ⟨_, ⟨τ₁, rfl⟩, rfl⟩ _ ⟨_, ⟨τ₂, rfl⟩, rfl⟩
      rw [dist_eq, dist_eq]
      dsimp [g]
      rw [cFatDecode_cFatMap, cFatDecode_cFatMap, ← map_sub, ← map_sub, homNorm_def, homNorm_def,
        inlLM_x, inlLM_t, inrLM_x, inrLM_t, abs_zero, add_zero, norm_zero, zero_pow two_ne_zero,
        zero_add]
      have hbd := (hg_diff_bounds (τ₁ := τ₁) (τ₂ := τ₂)).1
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 15 * √|cFatMap τ₁ - cFatMap τ₂|)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      linarith [abs_nonneg (cFatMap τ₁ - cFatMap τ₂)]
  have hg_cont : ContinuousOn g A :=
    (LipschitzOnWith.of_dist_le' fun _ hx _ hy ↦
      (isParabolicLipschitzGraphFun_iff.1 hg_lip).2.2 _ hx _ hy).continuousOn
  have hg_c1 : IsParabolicC1GraphFun V A g := by
    refine isParabolicC1GraphFun_iff.2 ⟨?_, hgO, fun _ ↦ 0, continuousOn_const, ?_⟩
    · rintro _ ⟨_, _, rfl⟩; exact inrLM_mem_verticalAxis _
    · rintro _ ⟨_, ⟨τ₁, rfl⟩, rfl⟩
      rw [hasParabolicDerivWithinAt_iff, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have htend0 : Tendsto (fun K : ℕ ↦ 200 * (35721 / 40000 : ℝ) ^ K) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (35721 / 40000 : ℝ) < 1)).const_mul 200
      obtain ⟨K, hK_lt⟩ := ((tendsto_order.1 htend0).2 (ε ^ 2 / 2) (by positivity)).exists
      let δ_t : ℝ := (5 / 231 : ℝ) * (10 / 21 : ℝ) ^ (2 * K)
      refine ⟨√δ_t, Real.sqrt_pos.2 (by positivity), fun q hq hdist ↦ ?_⟩
      rcases hq with ⟨⟨_, ⟨τ₂, rfl⟩, rfl⟩, hq_ne⟩
      have hpos_d : 0 < (inrLM 2 (cFatMap τ₂) - inrLM 2 (cFatMap τ₁)).homNorm :=
        homNorm_pos.2 (sub_ne_zero.2 hq_ne)
      have hhom_sq : (inrLM 2 (cFatMap τ₂) - inrLM 2 (cFatMap τ₁)).homNorm ^ 2 =
          |cFatMap τ₂ - cFatMap τ₁| := by
        rw [← map_sub, homNorm_sq, inrLM_x, inrLM_t, norm_zero, zero_pow two_ne_zero, zero_add]
      have ht_lt : |cFatMap τ₂ - cFatMap τ₁| < δ_t := by
        rw [← hhom_sq, ← dist_eq]
        exact (pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero).trans_eq
          (Real.sq_sqrt (by positivity))
      have hbd := (hg_diff_bounds (τ₁ := τ₂) (τ₂ := τ₁)).2 K ht_lt
      have hev0 : evalParabolicDiff V 0 (inrLM 2 (cFatMap τ₂) - inrLM 2 (cFatMap τ₁)) = 0 := by
        ext <;> simp
      have hnum_sq :
          (g (inrLM 2 (cFatMap τ₂)) - g (inrLM 2 (cFatMap τ₁)) -
            evalParabolicDiff V 0 (inrLM 2 (cFatMap τ₂) - inrLM 2 (cFatMap τ₁))).homNorm ^ 2 =
          ‖g_vec τ₂ - g_vec τ₁‖ ^ 2 := by
        rw [hev0, sub_zero]
        dsimp [g]
        rw [cFatDecode_cFatMap, cFatDecode_cFatMap, ← map_sub, homNorm_sq, inlLM_x, inlLM_t,
          abs_zero, add_zero]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (homNorm_nonneg _) hpos_d.le),
        ← Real.sqrt_sq (div_nonneg (homNorm_nonneg _) hpos_d.le), div_pow, hnum_sq, hhom_sq]
      have hquot_lt : ‖g_vec τ₂ - g_vec τ₁‖ ^ 2 / |cFatMap τ₂ - cFatMap τ₁| < ε ^ 2 := by
        have ht_pos : 0 < |cFatMap τ₂ - cFatMap τ₁| := hhom_sq ▸ sq_pos_of_pos hpos_d
        have hdiv_le := (div_le_iff₀ ht_pos).2 hbd
        linarith [sq_pos_of_pos hε]
      exact (Real.sqrt_lt_sqrt (by positivity) hquot_lt).trans_eq (Real.sqrt_sq hε.le)
  let G : Set (ParabolicSpace 2) := parabolicGraph A g
  have hG_c1 : IsVerticalParabolicC1Graph 2 2 G :=
    isVerticalParabolicC1Graph_iff.2 ⟨V, hvV, A, g, hg_c1, rfl⟩
  have hG_lipW : IsVerticalLipschitzGraphWith 2 2 15 G :=
    isVerticalLipschitzGraphWith_iff.2 ⟨by norm_num, V, hvV, A, g, hg_lip, rfl⟩
  have hG_lip : IsVerticalLipschitzGraph 2 2 G :=
    isVerticalLipschitzGraph_iff.2 ⟨15, hG_lipW⟩
  have hG_c1rect : IsVerticallyC1GRectifiable 2 2 G :=
    isVerticallyC1GRectifiable_iff.2 ⟨{G}, countable_singleton G,
      fun _ hH ↦ (mem_singleton_iff.1 hH) ▸ hG_c1,
      by rw [sUnion_singleton, sdiff_self, measure_empty]⟩
  have hG_rect : IsVerticallyParabolicRectifiable 2 2 G :=
    isVerticallyParabolicRectifiable_iff.2 hG_c1rect.isVerticallyLGRectifiable
  have hG_comp : IsCompact G := by
    have heq : G = (fun p ↦ p + g p) '' A := by ext p; simp [G, mem_parabolicGraph]
    rw [heq]; exact hA_comp.image_of_continuousOn (continuous_id.continuousOn.add hg_cont)
  have hG_lt_top : μH[(2 : ℝ)] G < ⊤ := by
    obtain ⟨R, hR⟩ := hG_comp.isBounded.subset_closedBall 0
    have hG_gen : IsLipschitzGraph 2 2 G :=
      isLipschitzGraph_iff.2 ⟨15, isLipschitzGraphWith_iff_or.2 (Or.inr hG_lipW)⟩
    exact (measure_mono (subset_inter Subset.rfl hR)).trans_lt
      (hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG_gen 0 R)
  have hG_pos : 0 < μH[(2 : ℝ)] G := by
    have htG : ParabolicSpace.t '' G = range cFatMap := by
      ext y; simp only [G, mem_image, mem_parabolicGraph]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨τ, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨τ, by simp [g]⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨inrLM 2 (cFatMap τ) + g (inrLM 2 (cFatMap τ)),
          ⟨inrLM 2 (cFatMap τ), ⟨cFatMap τ, ⟨τ, rfl⟩, rfl⟩, rfl⟩, by simp [g]⟩
    have hhold : HolderWith 1 2 (ParabolicSpace.t : ParabolicSpace 2 → ℝ) := fun p q ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq, NNReal.coe_ofNat, ENNReal.rpow_two,
        ENNReal.coe_one, one_mul, ← ENNReal.ofReal_pow (homNorm_nonneg _) 2]
      exact ENNReal.ofReal_le_ofReal (sub_t p q ▸ abs_t_le_homNorm_sq (p - q))
    have hle := (hhold.holderOnWith G).hausdorffMeasure_image_le
      (by positivity : (0 : ℝ≥0) < 2) zero_le_one
    rw [MeasureTheory.hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul,
      NNReal.coe_ofNat, mul_one, htG] at hle
    exact ((ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).trans_le
      volume_range_cFatMap_ge_half).trans_le hle
  have hdim_gt : (3 / 2 : ℝ≥0∞) < euclideanDimH G := by
    classical
    let decodeSpatial (x : ℝ) : ℝ :=
      if hx : x ∈ range spatialMap then dyadicRealMap hx.choose else 0
    have hdec_apply : ∀ σ : ℕ → Bool, decodeSpatial (spatialMap σ) = dyadicRealMap σ := fun σ ↦ by
      have hex : spatialMap σ ∈ range spatialMap := ⟨σ, rfl⟩
      dsimp only [decodeSpatial]
      rw [dite_eq_left hex, injective_spatialMap hex.choose_spec]
    let ψ : ParabolicEuclidean 2 → (Fin 2 → ℝ) :=
      fun z i ↦ decodeSpatial (z.fst.ofLp i)
    have hψ_hold : HolderOnWith 8 (4 / 5 : ℝ≥0) ψ (toEuclidean '' G) := by
      rintro _ ⟨_, h₁, rfl⟩ _ ⟨_, h₂, rfl⟩
      rw [mem_parabolicGraph] at h₁ h₂
      rcases h₁ with ⟨_, ⟨_, ⟨τ₁, rfl⟩, rfl⟩, rfl⟩
      rcases h₂ with ⟨_, ⟨_, ⟨τ₂, rfl⟩, rfl⟩, rfl⟩
      rw [edist_dist, edist_dist]
      have hdist_le : dist (ψ (toEuclidean (inrLM 2 (cFatMap τ₁) + g (inrLM 2 (cFatMap τ₁)))))
          (ψ (toEuclidean (inrLM 2 (cFatMap τ₂) + g (inrLM 2 (cFatMap τ₂))))) ≤
          8 * dist (toEuclidean (inrLM 2 (cFatMap τ₁) + g (inrLM 2 (cFatMap τ₁))))
            (toEuclidean (inrLM 2 (cFatMap τ₂) + g (inrLM 2 (cFatMap τ₂)))) ^ (4 / 5 : ℝ) := by
        rw [dist_pi_le_iff (by positivity)]
        intro i
        have hcoord : ∀ τ : ℕ → Bool,
            (toEuclidean (inrLM 2 (cFatMap τ) + g (inrLM 2 (cFatMap τ)))).fst.ofLp i =
              if i.1 = 0 then spatialMap (fun j ↦ τ (2 * j))
              else spatialMap (fun j ↦ τ (2 * j + 1)) := fun τ ↦ by
          dsimp [g, g_vec]
          rw [cFatDecode_cFatMap, zero_add]
        have hnorm_i : |(if i.1 = 0 then spatialMap (fun j ↦ τ₁ (2 * j))
              else spatialMap (fun j ↦ τ₁ (2 * j + 1))) -
            (if i.1 = 0 then spatialMap (fun j ↦ τ₂ (2 * j))
              else spatialMap (fun j ↦ τ₂ (2 * j + 1)))| ≤
            dist (toEuclidean (inrLM 2 (cFatMap τ₁) + g (inrLM 2 (cFatMap τ₁))))
              (toEuclidean (inrLM 2 (cFatMap τ₂) + g (inrLM 2 (cFatMap τ₂)))) := by
          rw [← hcoord τ₁, ← hcoord τ₂, dist_eq_norm]
          let z₁ := toEuclidean (inrLM 2 (cFatMap τ₁) + g (inrLM 2 (cFatMap τ₁)))
          let z₂ := toEuclidean (inrLM 2 (cFatMap τ₂) + g (inrLM 2 (cFatMap τ₂)))
          have hp := PiLp.norm_apply_le (z₁.fst - z₂.fst) i
          rw [PiLp.sub_apply, Real.norm_eq_abs] at hp
          have hfst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (z₁.fst - z₂.fst)),
              ← Real.sqrt_sq (norm_nonneg (z₁ - z₂))]
            refine Real.sqrt_le_sqrt ?_
            rw [WithLp.prod_norm_sq_eq_of_L2]
            exact le_add_of_nonneg_right (sq_nonneg _)
          exact hp.trans hfst
        dsimp only [ψ]
        rw [hcoord τ₁, hcoord τ₂, Real.dist_eq]
        fin_cases i
        · simp only [↓reduceIte] at hnorm_i ⊢
          rw [hdec_apply, hdec_apply]
          exact (dyadicRealMap_holder_spatialMap _ _).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hnorm_i (by positivity)) (by norm_num))
        · simp only [one_ne_zero, ↓reduceIte] at hnorm_i ⊢
          rw [hdec_apply, hdec_apply]
          exact (dyadicRealMap_holder_spatialMap _ _).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hnorm_i (by positivity)) (by norm_num))
      refine (ENNReal.ofReal_le_ofReal hdist_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
      norm_cast
    have hball_sub : Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ⊆
        ψ '' (toEuclidean '' G) := by
      intro w hw
      have hw0 : w 0 ∈ Icc (0 : ℝ) 1 := by
        have h := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).1 hw 0
        rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
      have hw1 : w 1 ∈ Icc (0 : ℝ) 1 := by
        have h := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).1 hw 1
        rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
      rw [← range_dyadicRealMap] at hw0 hw1
      obtain ⟨σ₀, hσ₀⟩ := hw0
      obtain ⟨σ₁, hσ₁⟩ := hw1
      let τ : ℕ → Bool := fun k ↦ if k % 2 = 0 then σ₀ (k / 2) else σ₁ (k / 2)
      have hτ0 : (fun j ↦ τ (2 * j)) = σ₀ := funext fun j ↦ by
        simp [τ, Nat.mul_div_right _ two_pos]
      have hτ1 : (fun j ↦ τ (2 * j + 1)) = σ₁ := funext fun j ↦ by
        have hm : (2 * j + 1) % 2 = 1 := by omega
        have hd : (2 * j + 1) / 2 = j := by omega
        simp [τ, hm, hd]
      let p : ParabolicSpace 2 := inrLM 2 (cFatMap τ) + g (inrLM 2 (cFatMap τ))
      have hpG : p ∈ G :=
        mem_parabolicGraph.2 ⟨inrLM 2 (cFatMap τ), ⟨cFatMap τ, ⟨τ, rfl⟩, rfl⟩, rfl⟩
      refine ⟨toEuclidean p, mem_image_of_mem toEuclidean hpG, ?_⟩
      ext i; fin_cases i
      · dsimp [ψ, p, g, g_vec]
        rw [cFatDecode_cFatMap, zero_add, hτ0, hdec_apply, hσ₀]
      · dsimp [ψ, p, g, g_vec]
        rw [cFatDecode_cFatMap, zero_add, hτ1, hdec_apply, hσ₁]
    have hdim_le := hψ_hold.dimH_image_le (by norm_num : (0 : ℝ≥0) < 4 / 5)
    have hdim_ball : (2 : ℝ≥0∞) ≤ dimH (ψ '' (toEuclidean '' G)) := by
      have hb : dimH (Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)) = 2 := by
        simpa using Real.dimH_ball_pi_fin (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
          (by norm_num : (0 : ℝ) < 1 / 4)
      exact hb.symm.le.trans (dimH_mono hball_sub)
    have h2_le := hdim_ball.trans hdim_le
    have h45_ne : (((4 / 5 : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
      rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_inj]; push_cast; norm_num
    rw [← euclideanDimH_def, ENNReal.le_div_iff_mul_le (Or.inl h45_ne)
      (Or.inl ENNReal.coe_ne_top)] at h2_le
    have hlt_32 : (3 / 2 : ℝ≥0∞) < 2 * ((4 / 5 : ℝ≥0) : ℝ≥0∞) := by
      have h1 : (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat, ENNReal.coe_ofNat]
      have h2 : (2 : ℝ≥0∞) * ((4 / 5 : ℝ≥0) : ℝ≥0∞) = ((2 * (4 / 5) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      rw [h1, h2, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast; norm_num
    exact hlt_32.trans_le h2_le
  exact ⟨G, hG_comp, hG_c1, hG_lip, hG_rect, hG_pos, hG_lt_top, hdim_gt⟩

/-- **Explicit universal refutations of Lemma 3.3 (`\label{HVlm1}`, `main.tex:263–265`) and
Theorem 6.1 (`\label{eucpr}`, `main.tex:756–758`) at $(n, m) = (2, 2)$**: neither vertical
$2$-Lipschitz graphs nor vertically parabolic $2$-rectifiable sets in $\mathbb{P}^2$ satisfy
$\dim_{\mathrm{H}, E}(E) \le 2 - 1 / 2$. -/
theorem not_forall_euclideanDimH_le_sub_half_vertical :
    ¬ (∀ G : Set (ParabolicSpace 2),
        IsVerticalLipschitzGraph 2 2 G → euclideanDimH G ≤ (2 : ℝ≥0∞) - 1 / 2) ∧
      ¬ (∀ E : Set (ParabolicSpace 2),
        IsVerticallyParabolicRectifiable 2 2 E → euclideanDimH E ≤ (2 : ℝ≥0∞) - 1 / 2) := by
  obtain ⟨G, _, _, hlip, hrect, _, _, hgt⟩ := exists_verticalGraph_two_two_gt_euclideanDimH
  have hsub : (2 : ℝ≥0∞) - 1 / 2 = 3 / 2 := by
    have h1 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
    have h2 : (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat, ENNReal.coe_ofNat]
    rw [h1, h2, ← ENNReal.coe_ofNat, ← ENNReal.coe_sub, ENNReal.coe_inj, ← NNReal.coe_inj]
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast; norm_num
  exact ⟨fun h1 ↦ (hgt.trans_le (hsub ▸ h1 G hlip)).false,
    fun h2 ↦ (hgt.trans_le (hsub ▸ h2 G hrect)).false⟩

end VerticalDimCounterexample

end

end ParabolicSpace

end Papers.arxiv_2103_16401
