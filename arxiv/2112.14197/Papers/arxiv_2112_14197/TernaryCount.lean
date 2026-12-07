module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import Papers.arxiv_2112_14197.TernaryBound
public import Papers.arxiv_2112_14197.TernaryMaskDP
public import Papers.arxiv_2112_14197.TernaryMaskCountSoundness
public import Papers.arxiv_2112_14197.TernaryCount6to13
public import Papers.arxiv_2112_14197.TernaryCount14_0
public import Papers.arxiv_2112_14197.TernaryCount14_1
public import Papers.arxiv_2112_14197.TernaryCount14_2
public import Papers.arxiv_2112_14197.TernaryCount14_3
public import Papers.arxiv_2112_14197.TernaryCount14_4
public import Papers.arxiv_2112_14197.TernaryCount14_5
public import Papers.arxiv_2112_14197.TernaryCount14_6
public import Papers.arxiv_2112_14197.TernaryCount14_7
public import Papers.arxiv_2112_14197.TernaryCount14_8

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Exact Ternary Twin Counts (`Table 3`) and `ρ₁₄ > 0.4119`

Combines the soundness theorem `evalAllChunks_eq` with the kernel evaluations in
`TernaryCount6to13` and `TernaryCount14_0`–`TernaryCount14_8` to certify every exact value
`λ_{s,t} = exactTwinCount s t` in Table 3 (`\label{table:lambda}`, `6 ≤ s ≤ 14`) of
Dudek–Grytczuk–Ruciński, *Long twins in random words* (`arXiv:2112.14197v3`), and proves
`ρ₁₄ = 27584397 / 66961566 > 0.4119` (`rho14_eq_and_gt`).
-/

public section

namespace Papers.arxiv_2112_14197

open Finset

/-! ### 1. Exact Evaluation at `s = 14` and Cumulative-to-Exact Conversion -/

/-- Exact evaluation of `evalAllChunks 14 7 61` obtained by summing the nine kernel-verified
right-half chunks `evalRightChunk_14_0` through `evalRightChunk_14_8`. -/
theorem evalAllChunks_14 :
    evalAllChunks 14 7 61 = (248901, 3445545, 4758075, 4782969) := by
  rw [evalAllChunks_def]
  dsimp only
  rw [show (14 - 14 / 2 : ℕ) = 7 by decide, ite_eq_right (by decide : ¬ (7 ≤ 5)),
    show 3 ^ (7 - 5) = 9 by decide]
  simp only [sumRightChunks_succ, sumRightChunks_zero,
    evalRightChunk_14_0, evalRightChunk_14_1, evalRightChunk_14_2,
    evalRightChunk_14_3, evalRightChunk_14_4, evalRightChunk_14_5,
    evalRightChunk_14_6, evalRightChunk_14_7, evalRightChunk_14_8, add4_apply]

private lemma exactTwinCount_eq_sub_cum (s t : ℕ) :
    exactTwinCount s t =
      (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 t w).card -
        (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 (t + 1) w).card := by
  have hsub : (Finset.univ.filter fun u : Fin s → Fin 3 ↦ HasRTwins 2 (t + 1) u) ⊆
      Finset.univ.filter fun u : Fin s → Fin 3 ↦ HasRTwins 2 t u := fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.mono_len (Nat.le_succ t)
  have hsdiff :
      (Finset.univ.filter fun u : Fin s → Fin 3 ↦ HasRTwins 2 t u) \
        (Finset.univ.filter fun u : Fin s → Fin 3 ↦ HasRTwins 2 (t + 1) u) =
      Finset.univ.filter fun u : Fin s → Fin 3 ↦ maxTwinLen 2 u = t := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      ← le_maxTwinLen_iff (by decide : 1 ≤ 2)]
    omega
  rw [exactTwinCount_def, ← hsdiff, Finset.card_sdiff_of_subset hsub]

private lemma cumTwinCount_eq_zero_of_lt {s t : ℕ} (ht : s / 2 < t) :
    (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 t w).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ htw
  have h2 := mul_le_of_hasRTwins htw
  omega

private lemma exactTwinCounts_of_evalAllChunks {s base chunkSz c0 c1 c2 c3 : ℕ}
    (hs14 : s ≤ 14) (hchunk : 0 < chunkSz) (hbase3 : 3 ≤ base) (hdiv : s / 2 = base)
    (heval : evalAllChunks s base chunkSz = (c0, c1, c2, c3)) :
    exactTwinCount s base = c0 ∧
    exactTwinCount s (base - 1) = c1 - c0 ∧
    exactTwinCount s (base - 2) = c2 - c1 ∧
    exactTwinCount s (base - 3) = c3 - c2 ∧
    (c3 = 3 ^ s → ∀ t < base - 3, exactTwinCount s t = 0) := by
  have heq := evalAllChunks_eq s base chunkSz hs14 hchunk
  dsimp only at heq
  rw [heval] at heq
  rcases heq with ⟨hc0, hc1, hc2, hc3⟩
  dsimp only at hc0 hc1 hc2 hc3
  have hb1 : (base - 1) + 1 = base := by omega
  have hb2 : (base - 2) + 1 = base - 1 := by omega
  have hb3 : (base - 3) + 1 = base - 2 := by omega
  have h0 := exactTwinCount_eq_sub_cum s base
  rw [← hc0, cumTwinCount_eq_zero_of_lt (by omega), Nat.sub_zero] at h0
  have h1 := exactTwinCount_eq_sub_cum s (base - 1)
  rw [hb1, ← hc0, ← hc1] at h1
  have h2 := exactTwinCount_eq_sub_cum s (base - 2)
  rw [hb2, ← hc1, ← hc2] at h2
  have h3 := exactTwinCount_eq_sub_cum s (base - 3)
  rw [hb3, ← hc2, ← hc3] at h3
  refine ⟨h0, h1, h2, h3, fun hfull t ht ↦ ?_⟩
  have hcum_eq : ∀ u : ℕ, u ≤ base - 3 →
      (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 u w).card = 3 ^ s := by
    intro u hu
    have hsub :
        (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 (base - 3) w) ⊆
          Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 u w := fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.mono_len hu
    have hlo : 3 ^ s ≤ (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 u w).card := by
      rw [← hfull, hc3]
      exact Finset.card_le_card hsub
    have hhi : (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 u w).card ≤ 3 ^ s := by
      simpa [Fintype.card_fun, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin s → Fin 3)) (fun w ↦ HasRTwins 2 u w)
    omega
  rw [exactTwinCount_eq_sub_cum, hcum_eq t (by omega), hcum_eq (t + 1) (by omega), Nat.sub_self]

/-! ### 2. Table 3 Exact Values (`6 ≤ s ≤ 14`) -/

/-- Exact Table 3 counts `λ_{6, t} = exactTwinCount 6 t` (`t = 1, 2, 3`). -/
theorem table3_s6 :
    exactTwinCount 6 1 = 42 ∧ exactTwinCount 6 2 = 594 ∧ exactTwinCount 6 3 = 93 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.1
  norm_num at h
  omega

/-- Exact Table 3 counts `λ_{7, t} = exactTwinCount 7 t` (`t = 1, 2, 3`). -/
theorem table3_s7 :
    exactTwinCount 7 1 = 6 ∧ exactTwinCount 7 2 = 1086 ∧ exactTwinCount 7 3 = 1095 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.2.1
  norm_num at h
  omega

/-- Exact Table 3 counts `λ_{8, t} = exactTwinCount 8 t` (`t = 1, ..., 4`). -/
theorem table3_s8 :
    exactTwinCount 8 1 = 0 ∧ exactTwinCount 8 2 = 822 ∧
    exactTwinCount 8 3 = 5118 ∧ exactTwinCount 8 4 = 621 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.2.2.1
  norm_num at h
  omega

/-- Exact Table 3 counts `λ_{9, t} = exactTwinCount 9 t` (`t = 1, ..., 4`). -/
theorem table3_s9 :
    exactTwinCount 9 1 = 0 ∧ exactTwinCount 9 2 = 288 ∧
    exactTwinCount 9 3 = 11010 ∧ exactTwinCount 9 4 = 8385 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.2.2.2.1
  norm_num at h
  omega

/-- Exact Table 3 counts `λ_{10, t} = exactTwinCount 10 t` (`t = 1, ..., 5`). -/
theorem table3_s10 :
    exactTwinCount 10 1 = 0 ∧ exactTwinCount 10 2 = 42 ∧
    exactTwinCount 10 3 = 10806 ∧ exactTwinCount 10 4 = 43776 ∧
    exactTwinCount 10 5 = 4425 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.2.2.2.2.1
  norm_num at h
  refine ⟨h.2.2.2.2 1 (by decide), ?_, ?_, ?_, ?_⟩ <;> omega

/-- Exact Table 3 counts `λ_{11, t} = exactTwinCount 11 t` (`t = 1, ..., 5`). -/
theorem table3_s11 :
    exactTwinCount 11 1 = 0 ∧ exactTwinCount 11 2 = 0 ∧
    exactTwinCount 11 3 = 5292 ∧ exactTwinCount 11 4 = 106032 ∧
    exactTwinCount 11 5 = 65823 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.2.2.2.2.2.1
  norm_num at h
  refine ⟨h.2.2.2.2 1 (by decide), ?_, ?_, ?_, ?_⟩ <;> omega

/-- Exact Table 3 counts `λ_{12, t} = exactTwinCount 12 t` (`t = 1, ..., 6`). -/
theorem table3_s12 :
    exactTwinCount 12 1 = 0 ∧ exactTwinCount 12 2 = 0 ∧
    exactTwinCount 12 3 = 1350 ∧ exactTwinCount 12 4 = 123750 ∧
    exactTwinCount 12 5 = 373638 ∧ exactTwinCount 12 6 = 32703 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_6_to_12.2.2.2.2.2.2
  norm_num at h
  refine ⟨h.2.2.2.2 1 (by decide), h.2.2.2.2 2 (by decide),
    ?_, ?_, ?_, ?_⟩ <;> omega

/-- Exact Table 3 counts `λ_{13, t} = exactTwinCount 13 t` (`t = 1, ..., 6`). -/
theorem table3_s13 :
    exactTwinCount 13 1 = 0 ∧ exactTwinCount 13 2 = 0 ∧
    exactTwinCount 13 3 = 162 ∧ exactTwinCount 13 4 = 75810 ∧
    exactTwinCount 13 5 = 992244 ∧ exactTwinCount 13 6 = 526107 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_13
  norm_num at h
  refine ⟨h.2.2.2.2 1 (by decide), h.2.2.2.2 2 (by decide),
    ?_, ?_, ?_, ?_⟩ <;> omega

/-- Exact Table 3 counts `λ_{14, t} = exactTwinCount 14 t` (`t = 1, ..., 7`). -/
theorem table3_s14 :
    exactTwinCount 14 1 = 0 ∧ exactTwinCount 14 2 = 0 ∧ exactTwinCount 14 3 = 0 ∧
    exactTwinCount 14 4 = 24894 ∧ exactTwinCount 14 5 = 1312530 ∧
    exactTwinCount 14 6 = 3196644 ∧ exactTwinCount 14 7 = 248901 := by
  have h := exactTwinCounts_of_evalAllChunks (by decide) (by decide) (by decide) rfl
    evalAllChunks_14
  norm_num at h
  refine ⟨h.2.2.2.2 1 (by decide), h.2.2.2.2 2 (by decide),
    h.2.2.2.2 3 (by decide), ?_, ?_, ?_, ?_⟩ <;> omega

/-- Complete verification of **Table 3** for all `6 ≤ s ≤ 14` and
`1 ≤ t ≤ s / 2`. -/
theorem table_lambda_exact :
    (exactTwinCount 6 1 = 42 ∧ exactTwinCount 6 2 = 594 ∧ exactTwinCount 6 3 = 93) ∧
    (exactTwinCount 7 1 = 6 ∧ exactTwinCount 7 2 = 1086 ∧ exactTwinCount 7 3 = 1095) ∧
    (exactTwinCount 8 1 = 0 ∧ exactTwinCount 8 2 = 822 ∧
      exactTwinCount 8 3 = 5118 ∧ exactTwinCount 8 4 = 621) ∧
    (exactTwinCount 9 1 = 0 ∧ exactTwinCount 9 2 = 288 ∧
      exactTwinCount 9 3 = 11010 ∧ exactTwinCount 9 4 = 8385) ∧
    (exactTwinCount 10 1 = 0 ∧ exactTwinCount 10 2 = 42 ∧
      exactTwinCount 10 3 = 10806 ∧ exactTwinCount 10 4 = 43776 ∧
      exactTwinCount 10 5 = 4425) ∧
    (exactTwinCount 11 1 = 0 ∧ exactTwinCount 11 2 = 0 ∧
      exactTwinCount 11 3 = 5292 ∧ exactTwinCount 11 4 = 106032 ∧
      exactTwinCount 11 5 = 65823) ∧
    (exactTwinCount 12 1 = 0 ∧ exactTwinCount 12 2 = 0 ∧
      exactTwinCount 12 3 = 1350 ∧ exactTwinCount 12 4 = 123750 ∧
      exactTwinCount 12 5 = 373638 ∧ exactTwinCount 12 6 = 32703) ∧
    (exactTwinCount 13 1 = 0 ∧ exactTwinCount 13 2 = 0 ∧
      exactTwinCount 13 3 = 162 ∧ exactTwinCount 13 4 = 75810 ∧
      exactTwinCount 13 5 = 992244 ∧ exactTwinCount 13 6 = 526107) ∧
    (exactTwinCount 14 1 = 0 ∧ exactTwinCount 14 2 = 0 ∧ exactTwinCount 14 3 = 0 ∧
      exactTwinCount 14 4 = 24894 ∧ exactTwinCount 14 5 = 1312530 ∧
      exactTwinCount 14 6 = 3196644 ∧ exactTwinCount 14 7 = 248901) :=
  ⟨table3_s6, table3_s7, table3_s8, table3_s9, table3_s10, table3_s11, table3_s12, table3_s13,
    table3_s14⟩

/-! ### 3. Block-Density Value `ρ₁₄ = 27584397 / 66961566 > 0.4119` -/

/-- Exact rational evaluation `ρ₁₄ = 27584397 / 66961566` and the strict lower bounds
`0.4119 < ρ₁₄` and `0.411 < ρ₁₄` used in Theorem 1.1. -/
theorem rho14_eq_and_gt :
    (∑ t ∈ Finset.Icc (1 : ℕ) 7, (t : ℝ) * (exactTwinCount 14 t : ℝ)) /
        ((14 : ℝ) * (3 : ℝ) ^ 14) =
      (27584397 : ℝ) / 66961566 ∧
    (0.4119 : ℝ) <
      (∑ t ∈ Finset.Icc (1 : ℕ) 7, (t : ℝ) * (exactTwinCount 14 t : ℝ)) /
        ((14 : ℝ) * (3 : ℝ) ^ 14) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := table3_s14
  have hsum :
      ∑ t ∈ Finset.Icc (1 : ℕ) 7, (t : ℝ) * (exactTwinCount 14 t : ℝ) =
        1 * (exactTwinCount 14 1 : ℝ) + 2 * (exactTwinCount 14 2 : ℝ) +
        3 * (exactTwinCount 14 3 : ℝ) + 4 * (exactTwinCount 14 4 : ℝ) +
        5 * (exactTwinCount 14 5 : ℝ) + 6 * (exactTwinCount 14 6 : ℝ) +
        7 * (exactTwinCount 14 7 : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton]
    push_cast
    ring
  have heq :
      (∑ t ∈ Finset.Icc (1 : ℕ) 7, (t : ℝ) * (exactTwinCount 14 t : ℝ)) /
          ((14 : ℝ) * (3 : ℝ) ^ 14) =
        (27584397 : ℝ) / 66961566 := by
    rw [hsum, h1, h2, h3, h4, h5, h6, h7]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

/-- Strict bound `0.411 < ρ₁₄` feeding `TernaryBound` in Theorem 1.1. -/
theorem rho14_gt_0411 :
    (0.411 : ℝ) <
      (∑ t ∈ Finset.Icc (1 : ℕ) (14 / 2), (t : ℝ) * (exactTwinCount 14 t : ℝ)) /
        ((14 : ℝ) * (3 : ℝ) ^ 14) := by
  change (0.411 : ℝ) <
    (∑ t ∈ Finset.Icc (1 : ℕ) 7, (t : ℝ) * (exactTwinCount 14 t : ℝ)) /
      ((14 : ℝ) * (3 : ℝ) ^ 14)
  linarith [rho14_eq_and_gt.2]

end Papers.arxiv_2112_14197
