module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic
public import PaperLib.Probability.Combinatorics.ChainLittlewoodOfford

import Mathlib.Tactic

/-!
# Chain and Pairwise-Separated Anti-Concentration Bounds

This module establishes the open-interval Littlewood–Offord chain anti-concentration bounds and
the 2-variable and 3-variable pairwise-separated anti-concentration observations for Rademacher
sums in `arXiv:2104.10005v4` under standard Lean axioms:

- **Erdős `k`-chain anti-concentration bounds**: `obs_keyantichain_inj`,
  `obs_keyantichain_inj_antitone`, `obs_keyantichain`, and two-sided tail complement corollaries
  `cubeProb_abs_ge_of_keyantichain_inj`, `cubeProb_abs_ge_of_keyantichain_inj_antitone`, and
  `cubeProb_abs_ge_of_keyantichain`.
- **Pairwise-separated 2-variable and 3-variable bounds**: `obs_k2_two_indices`, `obs_k2`,
  `cubeProb_abs_ge_of_obs_k2_two_indices`, `cubeProb_abs_ge_of_obs_k2`, `obs_k3_three_indices`,
  `obs_k3`, `cubeProb_abs_ge_of_obs_k3_three_indices`, and `cubeProb_abs_ge_of_obs_k3`.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 3.1, Observation 3.1 (lines 292–307): `obs_keyantichain`,
    `obs_keyantichain_inj`, `obs_keyantichain_inj_antitone`,
    `cubeProb_abs_ge_of_keyantichain_inj`, `cubeProb_abs_ge_of_keyantichain_inj_antitone`,
    `cubeProb_abs_ge_of_keyantichain`.
  - Section 3.1, Observation 3.2 (lines 320–332): `obs_k2_two_indices`, `obs_k2`,
    `cubeProb_abs_ge_of_obs_k2_two_indices`, `cubeProb_abs_ge_of_obs_k2`.
  - Section 3.1, Observation 3.3 (lines 334–343): `obs_k3_three_indices`, `obs_k3`,
    `cubeProb_abs_ge_of_obs_k3_three_indices`, `cubeProb_abs_ge_of_obs_k3`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Erdős Chain Anti-Concentration Bounds -/

/-- Coordinate-embedding form of the `k`-chain Littlewood–Offord bound: if `emb : Fin t ↪ ι`
selects `t` coordinates such that every `k`-subset `S` of `Fin t` has `∑ j ∈ S, |b (emb j)| ≥ α`,
then for every `x : ℝ` the open interval `(x - α, x + α)` has Rademacher probability at most
`Nat.sumLargestChoose k t / 2 ^ t`. -/
theorem obs_keyantichain_inj {ι : Type*} [Fintype ι] {t k : ℕ} (emb : Fin t ↪ ι)
    {b : ι → ℝ} {α : ℝ}
    (hsum : ∀ S : Finset (Fin t), S.card = k → α ≤ ∑ j ∈ S, |b (emb j)|) (x : ℝ) :
    cubeProb {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - α) (x + α)} ≤
      (Nat.sumLargestChoose k t : ℝ) / 2 ^ t := by
  classical
  let T : Finset ι := Finset.univ.map emb
  have hTcard : T.card = t := by simp [T]
  have hTsum : ∀ K ⊆ T, K.card = k → α ≤ ∑ i ∈ K, |b i| := by
    intro K hKT hKcard
    let S : Finset (Fin t) := Finset.univ.filter fun j ↦ emb j ∈ K
    have hmap : S.map emb = K := by
      ext i
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hj, heq⟩ ↦ heq ▸ hj, fun hiK ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hKT hiK)
      exact ⟨j, hiK, rfl⟩
    have hScard : S.card = k := by rw [← Finset.card_map emb, hmap, hKcard]
    have hsum_eq : ∑ i ∈ K, |b i| = ∑ j ∈ S, |b (emb j)| := by
      rw [← hmap, Finset.sum_map]
    rw [hsum_eq]
    exact hsum S hScard
  rw [cubeProb_apply, ← hTcard]
  simp_rw [cubeRademacherSum_apply]
  exact ProbabilityTheory.uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_le T hTsum x

private theorem tail_le_subset_of_antitone {t k : ℕ} (hkt : k ≤ t) {w : Fin t → ℝ}
    (hanti : Antitone w) {S : Finset (Fin t)} (hScard : S.card = k) :
    ∑ j : Fin k, w ⟨t - k + j.1, by omega⟩ ≤ ∑ i ∈ S, w i := by
  let tailFun : Fin k → Fin t := fun j ↦ ⟨t - k + j.1, by omega⟩
  have htail_inj : Function.Injective tailFun := fun j₁ j₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [tailFun] at hv; omega)
  let tailEmb : Fin k ↪ Fin t := ⟨tailFun, htail_inj⟩
  let L : Finset (Fin t) := Finset.univ.map tailEmb
  have hLcard : L.card = k := by simp [L]
  have hLsum : ∑ i ∈ L, w i = ∑ j : Fin k, w ⟨t - k + j.1, by omega⟩ := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [← hLsum]
  have hmemL : ∀ i : Fin t, i ∈ L ↔ t - k ≤ i.1 := fun i ↦ by
    simp only [L, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨⟨i.1 - (t - k), by omega⟩, Fin.ext ?_⟩⟩
    · have hv : (tailEmb j).1 = i.1 := congrArg Fin.val hj
      change t - k + j.1 = i.1 at hv
      omega
    · change t - k + (i.1 - (t - k)) = i.1
      omega
  have hsdiff_card : (L \ S).card = (S \ L).card := by
    have h₁ := Finset.card_sdiff_add_card_inter L S
    have h₂ := Finset.card_sdiff_add_card_inter S L
    rw [Finset.inter_comm L S] at h₁
    omega
  have hsdiff_le : ∑ j ∈ L \ S, w j ≤ ∑ i ∈ S \ L, w i := by
    rcases (L \ S).eq_empty_or_nonempty with hemp | ⟨j₀, hj₀⟩
    · have hemp' : S \ L = ∅ := Finset.card_eq_zero.mp (by rw [← hsdiff_card, hemp]; rfl)
      simp [hemp, hemp']
    · have hj₀L : t - k ≤ j₀.1 := (hmemL j₀).mp (Finset.mem_sdiff.mp hj₀).1
      let p : Fin t := ⟨t - k, lt_of_le_of_lt hj₀L j₀.2⟩
      have h_le_p : ∀ j ∈ L \ S, w j ≤ w p := fun j hj ↦
        hanti (Fin.le_def.mpr ((hmemL j).mp (Finset.mem_sdiff.mp hj).1))
      have h_ge_p : ∀ i ∈ S \ L, w p ≤ w i := fun i hi ↦ by
        have hi_notL : ¬ t - k ≤ i.1 := mt (hmemL i).mpr (Finset.mem_sdiff.mp hi).2
        exact hanti (Fin.le_def.mpr (by dsimp [p]; omega))
      exact (Finset.sum_le_sum h_le_p).trans <|
        (by simp [hsdiff_card] : ∑ _ ∈ L \ S, w p = ∑ _ ∈ S \ L, w p).trans_le
          (Finset.sum_le_sum h_ge_p)
  have hL : ∑ j ∈ L, w j = ∑ j ∈ L \ S, w j + ∑ j ∈ L ∩ S, w j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter L S), Finset.sdiff_union_inter]
  have hS : ∑ i ∈ S, w i = ∑ i ∈ S \ L, w i + ∑ i ∈ L ∩ S, w i := by
    rw [Finset.inter_comm L S, ← Finset.sum_union (Finset.disjoint_sdiff_inter S L),
      Finset.sdiff_union_inter]
  linarith

/-- Antitone coordinate-embedding form of the `k`-chain Littlewood–Offord bound: when
`j ↦ |b (emb j)|` is nonincreasing on `Fin t` and the `k` smallest embedded magnitudes sum to at
least `α`, `cubeRademacherSum b` falls in `(x - α, x + α)` with probability at most
`Nat.sumLargestChoose k t / 2 ^ t`. -/
theorem obs_keyantichain_inj_antitone {ι : Type*} [Fintype ι] {t k : ℕ} (hkt : k ≤ t)
    (emb : Fin t ↪ ι) {b : ι → ℝ} {α : ℝ}
    (hanti : Antitone fun j : Fin t ↦ |b (emb j)|)
    (htail : α ≤ ∑ j : Fin k, |b (emb ⟨t - k + j.1, by omega⟩)|) (x : ℝ) :
    cubeProb {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - α) (x + α)} ≤
      (Nat.sumLargestChoose k t : ℝ) / 2 ^ t :=
  obs_keyantichain_inj emb
    (fun _ hScard ↦ htail.trans (tail_le_subset_of_antitone hkt hanti hScard)) x

/-- Ordered-prefix `k`-chain Littlewood–Offord bound on `Fin s`: if `0 < k ≤ t ≤ s`, the first
`t` weights of `b : Fin s → ℝ` are positive and nonincreasing, and the last `k` of those `t`
weights sum to at least `α > 0`, then for every `x : ℝ`,
`cubeProb {ω | cubeRademacherSum b ω ∈ Set.Ioo (x - α) (x + α)} ≤ Nat.sumLargestChoose k t / 2 ^ t`.
-/
theorem obs_keyantichain {s t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t) (hts : t ≤ s)
    {b : Fin s → ℝ} {α : ℝ} (hα : 0 < α)
    (hb_anti : ∀ i j : Fin t, i ≤ j → b (Fin.castLE hts j) ≤ b (Fin.castLE hts i))
    (hb_pos : ∀ i : Fin t, 0 < b (Fin.castLE hts i))
    (htail : α ≤ ∑ j : Fin k, b ⟨t - k + j.1, by omega⟩) (x : ℝ) :
    cubeProb {ω : Fin s → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - α) (x + α)} ≤
      (Nat.sumLargestChoose k t : ℝ) / 2 ^ t := by
  let bScaled : Fin s → ℝ := fun i ↦ b i / α
  have hset : {ω : Fin s → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - α) (x + α)} =
      {ω : Fin s → Bool | cubeRademacherSum bScaled ω ∈ Set.Ioo (x / α - 1) (x / α + 1)} := by
    ext ω
    have hsum_div : cubeRademacherSum bScaled ω = cubeRademacherSum b ω / α := by
      simp only [bScaled, cubeRademacherSum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hsum_div]
    have h1 : x / α - 1 = (x - α) / α := by field_simp [hα.ne']
    have h2 : x / α + 1 = (x + α) / α := by field_simp [hα.ne']
    rw [h1, h2, div_lt_div_iff_of_pos_right hα, div_lt_div_iff_of_pos_right hα]
  rw [hset]
  let emb : Fin t ↪ Fin s := ⟨Fin.castLE hts, Fin.castLE_injective hts⟩
  let p : Fin t := ⟨t - k, Nat.sub_lt_of_pos_le hk0 hkt⟩
  have habs : ∀ j : Fin t, |bScaled (emb j)| = b (Fin.castLE hts j) / α := fun j ↦
    abs_of_pos (div_pos (hb_pos j) hα)
  refine obs_keyantichain_inj emb (fun S hScard ↦ ?_) (x / α)
  let tailFun : Fin k → Fin t := fun j ↦ ⟨t - k + j.1, by omega⟩
  have htail_inj : Function.Injective tailFun := fun j₁ j₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [tailFun] at hv; omega)
  let tailEmb : Fin k ↪ Fin t := ⟨tailFun, htail_inj⟩
  let L : Finset (Fin t) := Finset.univ.map tailEmb
  have hLcard : L.card = k := by simp [L]
  have hmemL : ∀ i : Fin t, i ∈ L ↔ p ≤ i := fun i ↦ by
    simp only [L, Finset.mem_map, Finset.mem_univ, true_and, Fin.le_def, p]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hi ↦ ⟨⟨i.1 - (t - k), by omega⟩, Fin.ext ?_⟩⟩
    · have hv : (tailEmb j).1 = i.1 := congrArg Fin.val hj
      change t - k + j.1 = i.1 at hv; omega
    · change t - k + (i.1 - (t - k)) = i.1; omega
  have hsdiff_card : (L \ S).card = (S \ L).card := by
    have h₁ := Finset.card_sdiff_add_card_inter L S
    have h₂ := Finset.card_sdiff_add_card_inter S L
    rw [Finset.inter_comm L S] at h₁; omega
  have h_le_p : ∀ j ∈ L \ S, |bScaled (emb j)| ≤ |bScaled (emb p)| := fun j hj ↦ by
    rw [habs j, habs p]
    exact div_le_div_of_nonneg_right (hb_anti p j ((hmemL j).mp (Finset.mem_sdiff.mp hj).1)) hα.le
  have h_ge_p : ∀ i ∈ S \ L, |bScaled (emb p)| ≤ |bScaled (emb i)| := fun i hi ↦ by
    have hi_lt : i ≤ p := le_of_lt (not_le.mp (mt (hmemL i).mpr (Finset.mem_sdiff.mp hi).2))
    rw [habs p, habs i]
    exact div_le_div_of_nonneg_right (hb_anti i p hi_lt) hα.le
  have hsdiff_le : ∑ j ∈ L \ S, |bScaled (emb j)| ≤ ∑ i ∈ S \ L, |bScaled (emb i)| :=
    (Finset.sum_le_sum h_le_p).trans <|
      (by simp [hsdiff_card] :
        ∑ _ ∈ L \ S, |bScaled (emb p)| = ∑ _ ∈ S \ L, |bScaled (emb p)|).trans_le
        (Finset.sum_le_sum h_ge_p)
  have hL_split : ∑ j ∈ L, |bScaled (emb j)| =
      ∑ j ∈ L \ S, |bScaled (emb j)| + ∑ j ∈ L ∩ S, |bScaled (emb j)| := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter L S), Finset.sdiff_union_inter]
  have hS_split : ∑ i ∈ S, |bScaled (emb i)| =
      ∑ i ∈ S \ L, |bScaled (emb i)| + ∑ i ∈ L ∩ S, |bScaled (emb i)| := by
    rw [Finset.inter_comm L S, ← Finset.sum_union (Finset.disjoint_sdiff_inter S L),
      Finset.sdiff_union_inter]
  have hL_ge_one : 1 ≤ ∑ j ∈ L, |bScaled (emb j)| := by
    rw [Finset.sum_map]
    have heq : (∑ j : Fin k, |bScaled (emb (tailEmb j))|) =
        (∑ j : Fin k, b ⟨t - k + j.1, by omega⟩) / α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [habs (tailEmb j)]
      rfl
    rw [heq, one_le_div hα]
    exact htail
  linarith

/-- Two-sided closed-tail lower bound `1 - Nat.sumLargestChoose k t / 2 ^ t ≤ Pr[|X| ≥ α]` from
`obs_keyantichain_inj` at `x = 0`. -/
theorem cubeProb_abs_ge_of_keyantichain_inj {ι : Type*} [Fintype ι] {t k : ℕ}
    (emb : Fin t ↪ ι) {b : ι → ℝ} {α : ℝ}
    (hsum : ∀ S : Finset (Fin t), S.card = k → α ≤ ∑ j ∈ S, |b (emb j)|) :
    1 - (Nat.sumLargestChoose k t : ℝ) / 2 ^ t ≤
      cubeProb {ω : ι → Bool | α ≤ |cubeRademacherSum b ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_keyantichain_inj emb hsum 0
  rw [zero_sub, zero_add] at h
  linarith

/-- Two-sided closed-tail lower bound `1 - Nat.sumLargestChoose k t / 2 ^ t ≤ Pr[|X| ≥ α]` from
`obs_keyantichain_inj_antitone` at `x = 0`. -/
theorem cubeProb_abs_ge_of_keyantichain_inj_antitone {ι : Type*} [Fintype ι] {t k : ℕ}
    (hkt : k ≤ t) (emb : Fin t ↪ ι) {b : ι → ℝ} {α : ℝ}
    (hanti : Antitone fun j : Fin t ↦ |b (emb j)|)
    (htail : α ≤ ∑ j : Fin k, |b (emb ⟨t - k + j.1, by omega⟩)|) :
    1 - (Nat.sumLargestChoose k t : ℝ) / 2 ^ t ≤
      cubeProb {ω : ι → Bool | α ≤ |cubeRademacherSum b ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_keyantichain_inj_antitone hkt emb hanti htail 0
  rw [zero_sub, zero_add] at h
  linarith

/-- Two-sided closed-tail lower bound `1 - Nat.sumLargestChoose k t / 2 ^ t ≤ Pr[|X| ≥ α]` on
`Fin s` under the ordered-prefix hypotheses of `obs_keyantichain`. -/
theorem cubeProb_abs_ge_of_keyantichain {s t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t) (hts : t ≤ s)
    {b : Fin s → ℝ} {α : ℝ} (hα : 0 < α)
    (hb_anti : ∀ i j : Fin t, i ≤ j → b (Fin.castLE hts j) ≤ b (Fin.castLE hts i))
    (hb_pos : ∀ i : Fin t, 0 < b (Fin.castLE hts i))
    (htail : α ≤ ∑ j : Fin k, b ⟨t - k + j.1, by omega⟩) :
    1 - (Nat.sumLargestChoose k t : ℝ) / 2 ^ t ≤
      cubeProb {ω : Fin s → Bool | α ≤ |cubeRademacherSum b ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_keyantichain hk0 hkt hts hα hb_anti hb_pos htail 0
  rw [zero_sub, zero_add] at h
  linarith

/-! ### Pairwise-Separated Two-Variable and Three-Variable Bounds -/

private theorem card_mem_Ioo_le_one_of_pairwise_dist {α : Type*} [Fintype α]
    {δ : ℝ} (f : α → ℝ) (x : ℝ)
    (hsep : ∀ u v : α, u ≠ v → 2 * δ ≤ |f u - f v|) :
    (Finset.univ.filter fun u : α ↦ f u ∈ Set.Ioo (x - δ) (x + δ)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra huv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo] at hu hv
  linarith [hsep u v huv, (abs_lt.mpr ⟨by linarith, by linarith⟩ : |f u - f v| < 2 * δ)]

private theorem cubeProb_mem_Ioo_le_inv_pow_of_inj {ι : Type*} [Fintype ι] {k : ℕ}
    (emb : Fin k ↪ ι) {δ : ℝ} (b : ι → ℝ) (x : ℝ)
    (hsep : ∀ u₁ u₂ : Fin k → Bool, u₁ ≠ u₂ →
      2 * δ ≤ |cubeRademacherSum (b ∘ emb) u₁ - cubeRademacherSum (b ∘ emb) u₂|) :
    cubeProb {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)} ≤
      1 / (2 : ℝ) ^ k := by
  classical
  let s : Finset ι := Finset.univ.map emb
  have hs_card : s.card = k := by simp [s]
  have hmem_emb (j : Fin k) : emb j ∈ s := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let eFinS : Fin k ≃ s :=
    { toFun := fun j ↦ ⟨emb j, hmem_emb j⟩
      invFun := fun y ↦ (Finset.mem_map.mp y.2).choose
      left_inv := fun j ↦ emb.injective (Finset.mem_map.mp (hmem_emb j)).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
  rw [cubeProb_conditioning_finset s]
  have hbound : ∀ v : {i : ι // i ∉ s} → Bool,
      cubeProb {u : s → Bool |
        (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈
          {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)}} ≤
        1 / (2 : ℝ) ^ k := by
    intro v
    let rest : ℝ := ∑ j : {i : ι // i ∉ s}, b j * boolSign (v j)
    let Φ : (Fin k → Bool) ≃ (s → Bool) := Equiv.arrowCongr eFinS (Equiv.refl Bool)
    have hcard_eq : Fintype.card (Fin k) = Fintype.card s := by simp [hs_card]
    rw [← cubeProb_preimage_equiv hcard_eq Φ, cubeProb_eq_sum_indicator, Fintype.card_fin]
    have hsplit : ∀ u : Fin k → Bool,
        cubeRademacherSum b
          (fun i : ι ↦ if h : i ∈ s then Φ u ⟨i, h⟩ else v ⟨i, h⟩) =
          cubeRademacherSum (b ∘ emb) u + rest := by
      intro u
      simp only [cubeRademacherSum_apply, Function.comp_apply]
      rw [← Equiv.sum_comp (Equiv.sumCompl (fun i : ι ↦ i ∈ s))
        (fun i ↦ b i * boolSign (if h : i ∈ s then Φ u ⟨i, h⟩ else v ⟨i, h⟩)),
        Fintype.sum_sum_type]
      congr 1
      · rw [← Equiv.sum_comp eFinS]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [eFinS, hmem_emb j, Φ, Equiv.arrowCongr]
      · exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]
    have hcard_le : (Finset.univ.filter fun u : Fin k → Bool ↦
        cubeRademacherSum (b ∘ emb) u ∈ Set.Ioo (x - rest - δ) (x - rest + δ)).card ≤ 1 :=
      card_mem_Ioo_le_one_of_pairwise_dist (cubeRademacherSum (b ∘ emb)) (x - rest) hsep
    let Ev : Set (Fin k → Bool) := Φ ⁻¹' {u : s → Bool |
      (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈
        {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)}}
    have hsum_ind : (∑ u : Fin k → Bool, Ev.indicator (1 : (Fin k → Bool) → ℝ) u) =
        ((Finset.univ.filter fun u : Fin k → Bool ↦
          cubeRademacherSum (b ∘ emb) u ∈ Set.Ioo (x - rest - δ) (x - rest + δ)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmem_iff : u ∈ Ev ↔
          cubeRademacherSum (b ∘ emb) u ∈ Set.Ioo (x - rest - δ) (x - rest + δ) := by
        simp only [Ev, Set.mem_preimage, Set.mem_ofPred_eq, hsplit u, Set.mem_Ioo]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hm : cubeRademacherSum (b ∘ emb) u ∈ Set.Ioo (x - rest - δ) (x - rest + δ)
      · rw [Set.indicator_of_mem (hmem_iff.mpr hm), ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]
        rfl
      · rw [Set.indicator_of_notMem (fun h ↦ hm (hmem_iff.mp h)),
          ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
    change ((2 : ℝ) ^ k)⁻¹ * (∑ u : Fin k → Bool, Ev.indicator (1 : (Fin k → Bool) → ℝ) u) ≤ _
    rw [hsum_ind]
    have hle1 : ((Finset.univ.filter fun u : Fin k → Bool ↦
        cubeRademacherSum (b ∘ emb) u ∈ Set.Ioo (x - rest - δ) (x - rest + δ)).card : ℝ) ≤ 1 :=
      by exact_mod_cast hcard_le
    calc
      ((2 : ℝ) ^ k)⁻¹ * ((Finset.univ.filter fun u : Fin k → Bool ↦
          cubeRademacherSum (b ∘ emb) u ∈ Set.Ioo (x - rest - δ) (x - rest + δ)).card : ℝ)
          ≤ ((2 : ℝ) ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = 1 / (2 : ℝ) ^ k := by ring
  calc
    ∫ v : {i : ι // i ∉ s} → Bool,
        cubeProb {u : s → Bool |
          (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈
            {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)}}
        ∂uniformBoolCubeMeasure {i : ι // i ∉ s}
        ≤ ∫ _ : {i : ι // i ∉ s} → Bool, (1 / (2 : ℝ) ^ k)
            ∂uniformBoolCubeMeasure {i : ι // i ∉ s} :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ cubeProb_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hbound)
    _ = 1 / (2 : ℝ) ^ k := by simp

private theorem pairwise_sep_fin2 {b₀ b₁ δ : ℝ} (hδ : 0 < δ) (hb₀ : δ ≤ b₀) (hb₁ : δ ≤ b₁)
    (hdiff : δ ≤ |b₀ - b₁|) :
    ∀ u₁ u₂ : Fin 2 → Bool, u₁ ≠ u₂ →
      2 * δ ≤ |cubeRademacherSum ![b₀, b₁] u₁ - cubeRademacherSum ![b₀, b₁] u₂| := by
  intro u₁ u₂ hne
  let d (x₁ x₂ : Bool) : ℤ := (if x₁ then 0 else 1) - (if x₂ then 0 else 1)
  have hd_val (x₁ x₂ : Bool) : boolSign x₁ - boolSign x₂ = 2 * (d x₁ x₂ : ℝ) := by
    cases x₁ <;> cases x₂ <;> simp [d] <;> norm_num
  have hd_mem (x₁ x₂ : Bool) : d x₁ x₂ = -1 ∨ d x₁ x₂ = 0 ∨ d x₁ x₂ = 1 := by
    cases x₁ <;> cases x₂ <;> decide
  have hd_zero (x₁ x₂ : Bool) : d x₁ x₂ = 0 → x₁ = x₂ := by cases x₁ <;> cases x₂ <;> decide
  have hrew : cubeRademacherSum ![b₀, b₁] u₁ - cubeRademacherSum ![b₀, b₁] u₂ =
      2 * (b₀ * (d (u₁ 0) (u₂ 0) : ℝ) + b₁ * (d (u₁ 1) (u₂ 1) : ℝ)) := by
    simp only [cubeRademacherSum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination b₀ * hd_val (u₁ 0) (u₂ 0) + b₁ * hd_val (u₁ 1) (u₂ 1)
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hge {y : ℝ} (h : δ ≤ y ∨ δ ≤ -y) : δ ≤ |y| :=
    h.elim (fun h ↦ h.trans (le_abs_self y)) (fun h ↦ h.trans (neg_le_abs y))
  have hstep : δ ≤ |b₀ * (d (u₁ 0) (u₂ 0) : ℝ) + b₁ * (d (u₁ 1) (u₂ 1) : ℝ)| := by
    rcases hd_mem (u₁ 0) (u₂ 0) with h0 | h0 | h0
    · rw [h0]; simp only [Int.cast_neg, Int.cast_one]
      rcases hd_mem (u₁ 1) (u₂ 1) with h1 | h1 | h1 <;> rw [h1] <;>
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
      · exact hge (Or.inr (by linarith))
      · exact hge (Or.inr (by linarith))
      · exact hge ((le_abs.mp hdiff).symm.imp (fun h ↦ by linarith) (fun h ↦ by linarith))
    · rw [h0]; simp only [Int.cast_zero, mul_zero, zero_add]
      rcases hd_mem (u₁ 1) (u₂ 1) with h1 | h1 | h1
      · rw [h1]; simp only [Int.cast_neg, Int.cast_one]; exact hge (Or.inr (by linarith))
      · exfalso; apply hne; ext j; fin_cases j
        · exact hd_zero _ _ h0
        · exact hd_zero _ _ h1
      · rw [h1]; simp only [Int.cast_one]; exact hge (Or.inl (by linarith))
    · rw [h0]; simp only [Int.cast_one]
      rcases hd_mem (u₁ 1) (u₂ 1) with h1 | h1 | h1 <;> rw [h1] <;>
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
      · exact hge ((le_abs.mp hdiff).imp (fun h ↦ by linarith) (fun h ↦ by linarith))
      · exact hge (Or.inl (by linarith))
      · exact hge (Or.inl (by linarith))
  linarith

/-- Two-index pairwise-separated anti-concentration bound: if distinct coordinates `i₁ ≠ i₂`
satisfy `0 < δ`, `|b i₁| ≥ δ`, `|b i₂| ≥ δ`, and `||b i₁| - |b i₂|| ≥ δ`, then for every `x : ℝ`,
`cubeProb {ω | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 4`. -/
theorem obs_k2_two_indices {ι : Type*} [Fintype ι] {i₁ i₂ : ι} (hij : i₁ ≠ i₂)
    {b : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb₁ : δ ≤ |b i₁|) (hb₂ : δ ≤ |b i₂|) (hdiff : δ ≤ |(|b i₁| - |b i₂|)|) (x : ℝ) :
    cubeProb {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 4 := by
  rw [← cubeProb_abs_weights b]
  let emb : Fin 2 ↪ ι :=
    { toFun := ![i₁, i₂]
      inj' := fun j₁ j₂ h ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact False.elim (hij h)
        · exact False.elim (hij h.symm)
        · rfl }
  have hcomp : (fun i ↦ |b i|) ∘ emb = ![|b i₁|, |b i₂|] := by ext j; fin_cases j <;> rfl
  have h := cubeProb_mem_Ioo_le_inv_pow_of_inj emb (fun i ↦ |b i|) x (by
    rw [hcomp]; exact pairwise_sep_fin2 hδ hb₁ hb₂ hdiff)
  exact h.trans_eq (by norm_num)

/-- Two-variable prefix anti-concentration bound on `Fin l`: if `0 < δ`, `b 0 ≥ δ`, `b 1 ≥ δ`,
and `|b 0 - b 1| ≥ δ`, then for every `x : ℝ`,
`cubeProb {ω | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 4`. -/
theorem obs_k2 {l : ℕ} (hl : 2 ≤ l) {b : Fin l → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb₀ : δ ≤ b ⟨0, by omega⟩) (hb₁ : δ ≤ b ⟨1, by omega⟩)
    (hdiff : δ ≤ |b ⟨0, by omega⟩ - b ⟨1, by omega⟩|) (x : ℝ) :
    cubeProb {ω : Fin l → Bool | cubeRademacherSum b ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 4 := by
  have hne : (⟨0, by omega⟩ : Fin l) ≠ ⟨1, by omega⟩ := by simp
  have habs₀ : |b ⟨0, by omega⟩| = b ⟨0, by omega⟩ := abs_of_pos (lt_of_lt_of_le hδ hb₀)
  have habs₁ : |b ⟨1, by omega⟩| = b ⟨1, by omega⟩ := abs_of_pos (lt_of_lt_of_le hδ hb₁)
  refine obs_k2_two_indices hne hδ (by rw [habs₀]; exact hb₀) (by rw [habs₁]; exact hb₁) ?_ x
  rw [habs₀, habs₁]; exact hdiff

/-- Two-sided closed-tail lower bound `3 / 4 ≤ Pr[|X| ≥ δ]` from `obs_k2_two_indices` at
`x = 0`. -/
theorem cubeProb_abs_ge_of_obs_k2_two_indices {ι : Type*} [Fintype ι] {i₁ i₂ : ι} (hij : i₁ ≠ i₂)
    {b : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb₁ : δ ≤ |b i₁|) (hb₂ : δ ≤ |b i₂|) (hdiff : δ ≤ |(|b i₁| - |b i₂|)|) :
    3 / 4 ≤ cubeProb {ω : ι → Bool | δ ≤ |cubeRademacherSum b ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_k2_two_indices hij hδ hb₁ hb₂ hdiff 0
  rw [zero_sub, zero_add] at h
  linarith

/-- Two-sided closed-tail lower bound `3 / 4 ≤ Pr[|X| ≥ δ]` from `obs_k2` at `x = 0`. -/
theorem cubeProb_abs_ge_of_obs_k2 {l : ℕ} (hl : 2 ≤ l) {b : Fin l → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb₀ : δ ≤ b ⟨0, by omega⟩) (hb₁ : δ ≤ b ⟨1, by omega⟩)
    (hdiff : δ ≤ |b ⟨0, by omega⟩ - b ⟨1, by omega⟩|) :
    3 / 4 ≤ cubeProb {ω : Fin l → Bool | δ ≤ |cubeRademacherSum b ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_k2 hl hδ hb₀ hb₁ hdiff 0
  rw [zero_sub, zero_add] at h
  linarith

private theorem pairwise_sep_fin3 {c₀ c₁ c₂ δ : ℝ} (hδ : 0 ≤ δ)
    (hc₂ : δ ≤ c₂) (hc₁₂ : δ ≤ c₁ - c₂) (hc₀₁ : δ ≤ c₀ - c₁)
    (hdiff : δ ≤ |c₀ - c₁ - c₂|) :
    ∀ u₁ u₂ : Fin 3 → Bool, u₁ ≠ u₂ →
      2 * δ ≤ |cubeRademacherSum ![c₀, c₁, c₂] u₁ - cubeRademacherSum ![c₀, c₁, c₂] u₂| := by
  intro u₁ u₂ hne
  let d (b₁ b₂ : Bool) : ℤ := (if b₁ then 0 else 1) - (if b₂ then 0 else 1)
  have hd_val (b₁ b₂ : Bool) : boolSign b₁ - boolSign b₂ = 2 * (d b₁ b₂ : ℝ) := by
    cases b₁ <;> cases b₂ <;> simp [d] <;> norm_num
  have hd_le (b₁ b₂ : Bool) : |(d b₁ b₂ : ℝ)| ≤ 1 := by
    cases b₁ <;> cases b₂ <;> simp [d]
  have hd_cases (b₁ b₂ : Bool) : d b₁ b₂ = 0 ∧ b₁ = b₂ ∨ |(d b₁ b₂ : ℝ)| = 1 := by
    cases b₁ <;> cases b₂ <;> simp [d]
  have hrew : cubeRademacherSum ![c₀, c₁, c₂] u₁ - cubeRademacherSum ![c₀, c₁, c₂] u₂ =
      2 * (c₀ * (d (u₁ 0) (u₂ 0) : ℝ) + c₁ * (d (u₁ 1) (u₂ 1) : ℝ) +
        c₂ * (d (u₁ 2) (u₂ 2) : ℝ)) := by
    simp only [cubeRademacherSum_apply, Fin.sum_univ_three]
    change (c₀ * boolSign (u₁ 0) + c₁ * boolSign (u₁ 1) + c₂ * boolSign (u₁ 2)) -
      (c₀ * boolSign (u₂ 0) + c₁ * boolSign (u₂ 1) + c₂ * boolSign (u₂ 2)) = _
    linear_combination c₀ * hd_val (u₁ 0) (u₂ 0) + c₁ * hd_val (u₁ 1) (u₂ 1) +
      c₂ * hd_val (u₁ 2) (u₂ 2)
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hc₂_pos : 0 ≤ c₂ := le_trans hδ hc₂
  have hc₁_pos : 0 ≤ c₁ := by linarith
  have hc₀_pos : 0 ≤ c₀ := by linarith
  have hstep : δ ≤ |c₀ * (d (u₁ 0) (u₂ 0) : ℝ) + c₁ * (d (u₁ 1) (u₂ 1) : ℝ) +
      c₂ * (d (u₁ 2) (u₂ 2) : ℝ)| := by
    rcases hd_cases (u₁ 0) (u₂ 0) with ⟨h0, he0⟩ | h0
    · rw [h0]; simp only [Int.cast_zero, mul_zero, zero_add]
      rcases hd_cases (u₁ 1) (u₂ 1) with ⟨h1, he1⟩ | h1
      · rw [h1]; simp only [Int.cast_zero, mul_zero, zero_add]
        rcases hd_cases (u₁ 2) (u₂ 2) with ⟨_, he2⟩ | h2
        · exfalso; apply hne; ext j; fin_cases j <;> assumption
        · rw [abs_mul, abs_of_nonneg hc₂_pos, h2, mul_one]; exact hc₂
      · have htri := abs_sub_abs_le_abs_sub (c₁ * (d (u₁ 1) (u₂ 1) : ℝ))
          (-(c₂ * (d (u₁ 2) (u₂ 2) : ℝ)))
        simp only [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg hc₁_pos,
          abs_of_nonneg hc₂_pos, h1, mul_one] at htri
        have hle2 : c₂ * |(d (u₁ 2) (u₂ 2) : ℝ)| ≤ c₂ := by nlinarith [hd_le (u₁ 2) (u₂ 2)]
        linarith [le_abs_self (c₁ - c₂ * |(d (u₁ 2) (u₂ 2) : ℝ)|)]
    · have h0_pm : (d (u₁ 0) (u₂ 0) : ℝ) = 1 ∨ (d (u₁ 0) (u₂ 0) : ℝ) = -1 :=
        eq_or_eq_neg_of_abs_eq h0
      have hm1 : d (u₁ 1) (u₂ 1) = -1 ∨ d (u₁ 1) (u₂ 1) = 0 ∨ d (u₁ 1) (u₂ 1) = 1 := by
        cases u₁ 1 <;> cases u₂ 1 <;> decide
      have hm2 : d (u₁ 2) (u₂ 2) = -1 ∨ d (u₁ 2) (u₂ 2) = 0 ∨ d (u₁ 2) (u₂ 2) = 1 := by
        cases u₁ 2 <;> cases u₂ 2 <;> decide
      rcases h0_pm with hd0 | hd0
      · rw [hd0, mul_one]
        rcases hm1 with r1 | r1 | r1 <;> rcases hm2 with r2 | r2 | r2
        · rw [r1, r2]; simp only [Int.cast_neg, Int.cast_one]
          rwa [show c₀ + c₁ * -1 + c₂ * -1 = c₀ - c₁ - c₂ by ring]
        · rw [r1, r2]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_neg, Int.cast_one]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_zero]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_zero, Int.cast_one]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_one, Int.cast_neg]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_one, Int.cast_zero]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [r1, r2]; simp only [Int.cast_one]
          exact le_trans (by linarith) (le_abs_self _)
      · rw [hd0]
        rcases hm1 with r1 | r1 | r1 <;> rcases hm2 with r2 | r2 | r2
        · rw [r1, r2]; simp only [Int.cast_neg, Int.cast_one]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_neg, Int.cast_one]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_zero]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_zero, Int.cast_one]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_one, Int.cast_neg]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_one, Int.cast_zero]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [r1, r2]; simp only [Int.cast_one]
          rw [show c₀ * -1 + c₁ * 1 + c₂ * 1 = -(c₀ - c₁ - c₂) by ring, abs_neg]
          exact hdiff
  linarith

/-- Three-index pairwise-separated anti-concentration bound: if pairwise distinct coordinates
`i₁, i₂, i₃` satisfy `0 < δ`, `|c i₃| ≥ δ`, `|c i₂| - |c i₃| ≥ δ`, `|c i₁| - |c i₂| ≥ δ`, and
`||c i₁| - |c i₂| - |c i₃|| ≥ δ`, then for every `x : ℝ`,
`cubeProb {ω | cubeRademacherSum c ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 8`. -/
theorem obs_k3_three_indices {ι : Type*} [Fintype ι] {i₁ i₂ i₃ : ι}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {c : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc₃ : δ ≤ |c i₃|) (hc₂₃ : δ ≤ |c i₂| - |c i₃|) (hc₁₂ : δ ≤ |c i₁| - |c i₂|)
    (hdiff : δ ≤ |(|c i₁| - |c i₂| - |c i₃|)|) (x : ℝ) :
    cubeProb {ω : ι → Bool | cubeRademacherSum c ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 8 := by
  rw [← cubeProb_abs_weights c]
  let emb : Fin 3 ↪ ι :=
    { toFun := ![i₁, i₂, i₃]
      inj' := fun j₁ j₂ h ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact False.elim (h12 h)
        · exact False.elim (h13 h)
        · exact False.elim (h12 h.symm)
        · rfl
        · exact False.elim (h23 h)
        · exact False.elim (h13 h.symm)
        · exact False.elim (h23 h.symm)
        · rfl }
  have hcomp : (fun i ↦ |c i|) ∘ emb = ![|c i₁|, |c i₂|, |c i₃|] := by
    ext j; fin_cases j <;> rfl
  have h := cubeProb_mem_Ioo_le_inv_pow_of_inj emb (fun i ↦ |c i|) x (by
    rw [hcomp]; exact pairwise_sep_fin3 hδ.le hc₃ hc₂₃ hc₁₂ hdiff)
  exact h.trans_eq (by norm_num)

/-- Three-variable prefix anti-concentration bound on `Fin m`: if `0 < δ`, `c 2 ≥ δ`,
`c 1 - c 2 ≥ δ`, `c 0 - c 1 ≥ δ`, and `|c 0 - c 1 - c 2| ≥ δ`, then for every `x : ℝ`,
`cubeProb {ω | cubeRademacherSum c ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 8`. -/
theorem obs_k3 {m : ℕ} (hm : 3 ≤ m) {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc₂ : δ ≤ c ⟨2, by omega⟩)
    (hc₁₂ : δ ≤ c ⟨1, by omega⟩ - c ⟨2, by omega⟩)
    (hc₀₁ : δ ≤ c ⟨0, by omega⟩ - c ⟨1, by omega⟩)
    (hdiff : δ ≤ |c ⟨0, by omega⟩ - c ⟨1, by omega⟩ - c ⟨2, by omega⟩|) (x : ℝ) :
    cubeProb {ω : Fin m → Bool | cubeRademacherSum c ω ∈ Set.Ioo (x - δ) (x + δ)} ≤ 1 / 8 := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp
  have habs₂ : |c ⟨2, by omega⟩| = c ⟨2, by omega⟩ := abs_of_pos (lt_of_lt_of_le hδ hc₂)
  have habs₁ : |c ⟨1, by omega⟩| = c ⟨1, by omega⟩ := abs_of_pos (by linarith)
  have habs₀ : |c ⟨0, by omega⟩| = c ⟨0, by omega⟩ := abs_of_pos (by linarith)
  refine obs_k3_three_indices h01 h02 h12 hδ
    (by rw [habs₂]; exact hc₂) (by rw [habs₁, habs₂]; exact hc₁₂)
    (by rw [habs₀, habs₁]; exact hc₀₁) ?_ x
  rw [habs₀, habs₁, habs₂]; exact hdiff

/-- Two-sided closed-tail lower bound `7 / 8 ≤ Pr[|X| ≥ δ]` from `obs_k3_three_indices` at
`x = 0`. -/
theorem cubeProb_abs_ge_of_obs_k3_three_indices {ι : Type*} [Fintype ι] {i₁ i₂ i₃ : ι}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {c : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc₃ : δ ≤ |c i₃|) (hc₂₃ : δ ≤ |c i₂| - |c i₃|) (hc₁₂ : δ ≤ |c i₁| - |c i₂|)
    (hdiff : δ ≤ |(|c i₁| - |c i₂| - |c i₃|)|) :
    7 / 8 ≤ cubeProb {ω : ι → Bool | δ ≤ |cubeRademacherSum c ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_k3_three_indices h12 h13 h23 hδ hc₃ hc₂₃ hc₁₂ hdiff 0
  rw [zero_sub, zero_add] at h
  linarith

/-- Two-sided closed-tail lower bound `7 / 8 ≤ Pr[|X| ≥ δ]` from `obs_k3` at `x = 0`. -/
theorem cubeProb_abs_ge_of_obs_k3 {m : ℕ} (hm : 3 ≤ m) {c : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc₂ : δ ≤ c ⟨2, by omega⟩)
    (hc₁₂ : δ ≤ c ⟨1, by omega⟩ - c ⟨2, by omega⟩)
    (hc₀₁ : δ ≤ c ⟨0, by omega⟩ - c ⟨1, by omega⟩)
    (hdiff : δ ≤ |c ⟨0, by omega⟩ - c ⟨1, by omega⟩ - c ⟨2, by omega⟩|) :
    7 / 8 ≤ cubeProb {ω : Fin m → Bool | δ ≤ |cubeRademacherSum c ω|} := by
  rw [cubeProb_abs_ge_eq_one_sub_Ioo]
  have h := obs_k3 hm hδ hc₂ hc₁₂ hc₀₁ hdiff 0
  rw [zero_sub, zero_add] at h
  linarith

end Papers.arxiv_2104_10005
