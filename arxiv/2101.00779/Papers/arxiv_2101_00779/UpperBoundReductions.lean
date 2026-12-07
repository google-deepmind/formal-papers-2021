module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matija Bucić and Amir Khamseh,
"The (t-1)-chromatic Ramsey number for paths", arXiv:2101.00779 (v2),
https://arxiv.org/abs/2101.00779. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2101_00779.Defs

import PaperLib.Combinatorics.Ramsey.PathRamsey
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Rearrangement

/-!
# Prefix Stabilization, Two-Color Specialization, and Threshold Reductions

Prefix reduction and stabilization, two-color path Ramsey specialization, the small-length base
case $\ell_1 \le 3$, and weighted threshold reduction inequalities for $s(\ell_1, \dots, \ell_t)$
from Matija Bucić and Amir Khamseh, *The $(t-1)$-chromatic Ramsey number for paths*
(`arXiv:2101.00779v2`, Section 2 and Subsection 3.2).

## Source correspondence

Source file: `main.tex` (`arXiv:2101.00779v2`):

- Section 2, Lemma 2.2: `pathChromaticRamsey_le_prefix'`, `pathChromaticRamsey_le_prefix`,
  `pathChromaticRamsey_eq_prefix_of_ge`.
- Section 2, Theorem 2.1: `pathChromaticRamsey_fin_two_eq_edgeRamseyNumber₂`,
  `pathChromaticRamsey_fin_two`, `pathChromaticRamsey_pair`.
- Subsection 3.2, Lemma 3.3: `pathChromaticRamsey_le_pathRamseyBound_of_le_three`.
- Subsection 3.2, Claim 3.5, Claim 3.6, Claim 3.7:
  `last_le_pathRamseyBound_of_prefix_le`, `sorted_sub_two_mul_pathRamseyBound_le`,
  `remove_sub_two_mul_pathRamseyBound_le`.
-/

public section

namespace Papers.arxiv_2101_00779

open SimpleGraph

/-! ### 1. Prefix Reduction and Stabilization -/

/-- Prefix color-merging bound (unrestricted lengths): for `3 ≤ t` and any `ℓ : Fin t → ℕ`,
`pathChromaticRamsey ℓ ≤ pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE _ i))`. -/
theorem pathChromaticRamsey_le_prefix' {t : ℕ} (ht : 3 ≤ t) (ℓ : Fin t → ℕ) :
    pathChromaticRamsey ℓ ≤
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) := by
  let π : Fin t → Fin (t - 1) := fun j ↦ ⟨min j.val (t - 2), by omega⟩
  have hπ : Function.RightInverse (Fin.castLE (Nat.sub_le t 1)) π := fun i ↦ by
    ext
    simp [π]
    omega
  exact pathChromaticRamsey_le_of_rightInverse (by simp; omega) hπ

/-- Prefix color-merging bound for nontrivial paths: for `3 ≤ t` and `2 ≤ ℓ i` for all `i`,
`pathChromaticRamsey ℓ ≤ pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE _ i))`. -/
theorem pathChromaticRamsey_le_prefix {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (_h₂ : ∀ i, 2 ≤ ℓ i) :
    pathChromaticRamsey ℓ ≤
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) :=
  pathChromaticRamsey_le_prefix' ht ℓ

/-- Prefix stabilization when the last path length is at least the prefix Ramsey number: for
`3 ≤ t`, `2 ≤ ℓ i` for all `i`, and
`pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE _ i)) ≤ ℓ ⟨t - 1, _⟩`, we have
`pathChromaticRamsey ℓ = pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE _ i))`. -/
theorem pathChromaticRamsey_eq_prefix_of_ge {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i)
    (hge : pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) ≤
      ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩) :
    pathChromaticRamsey ℓ =
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) := by
  let ℓ' : Fin (t - 1) → ℕ := fun i ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)
  set n : ℕ := pathChromaticRamsey ℓ'
  refine le_antisymm (pathChromaticRamsey_le_prefix ht h₂) ?_
  have hn2 : 2 ≤ n :=
    two_le_pathChromaticRamsey (by simp; omega) (fun i ↦ h₂ (Fin.castLE (Nat.sub_le t 1) i))
  have hnot_pre : ¬ (⊤ : SimpleGraph (Fin (n - 1))).IsAvoidColorRamsey
      (fun i ↦ pathGraph (ℓ' i)) :=
    (lt_pathChromaticRamsey_iff (by simp; omega)).mp (by omega)
  rw [isAvoidColorRamsey_top_iff] at hnot_pre
  simp only [not_forall, not_exists] at hnot_pre
  obtain ⟨C₀, hC₀⟩ := hnot_pre
  have hnot_full : ¬ (⊤ : SimpleGraph (Fin (n - 1))).IsAvoidColorRamsey
      (fun j ↦ pathGraph (ℓ j)) := by
    rw [isAvoidColorRamsey_top_iff]
    intro hfull
    let C : TopEdgeLabeling (Fin (n - 1)) (Fin t) :=
      C₀.compRight (Fin.castLE (Nat.sub_le t 1))
    obtain ⟨j, hj⟩ := hfull C
    by_cases hjlt : j.val < t - 1
    · let i : Fin (t - 1) := ⟨j.val, hjlt⟩
      have hcast : Fin.castLE (Nat.sub_le t 1) i = j := by ext; rfl
      have hlg : C.labelGraph j = C₀.labelGraph i := by
        rw [← hcast]
        exact C₀.labelGraph_compRight_of_injective (Fin.castLEEmb (Nat.sub_le t 1)).injective i
      exact hC₀ i (hlg ▸ hcast ▸ hj)
    · have hj_eq : j = ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ := by
        ext; dsimp; omega
      rw [hj_eq] at hj
      obtain ⟨f⟩ := hj
      have hcard :
          Fintype.card (Fin (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩)) ≤
            Fintype.card (Fin (n - 1)) :=
        Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard
      omega
  have hlt : n - 1 < pathChromaticRamsey ℓ :=
    (lt_pathChromaticRamsey_iff (by simp; omega)).mpr hnot_full
  omega

/-! ### 2. Two-Color Formula and Small-Length Base Case -/

private lemma chromaticRamseySubOne_fin_two_eq_edgeRamseyNumber₂ {W : Fin 2 → Type*}
    (H : ∀ i : Fin 2, SimpleGraph (W i)) :
    chromaticRamseySubOne H = edgeRamseyNumber₂ (H 0) (H 1) := by
  change SimpleGraph.chromaticRamseySubOne H = SimpleGraph.edgeRamseyNumber₂ (H 0) (H 1)
  rw [SimpleGraph.chromaticRamseySubOne_def, SimpleGraph.edgeRamseyNumber₂_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, isAvoidColorRamsey_top_iff]
  refine ⟨fun h ↦ IsEdgeRamsey₂.symm (isEdgeRamsey₂_iff.mpr fun C ↦ ?_), fun h C ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h C
    fin_cases i <;> dsimp at hi
    · rw [← TopEdgeLabeling.labelGraph_one_eq_compl C] at hi
      exact Or.inr hi
    · rw [TopEdgeLabeling.labelGraph_one_eq_compl C, compl_compl] at hi
      exact Or.inl hi
  · rcases isEdgeRamsey₂_iff.mp h.symm C with h₁ | h₀
    · refine ⟨1, ?_⟩
      rwa [TopEdgeLabeling.labelGraph_one_eq_compl C, compl_compl]
    · refine ⟨0, ?_⟩
      rwa [← TopEdgeLabeling.labelGraph_one_eq_compl C]

/-- On `Fin 2`, `pathChromaticRamsey ℓ` equals the classical two-color path Ramsey number
`edgeRamseyNumber₂ (pathGraph (ℓ 0)) (pathGraph (ℓ 1))`. -/
theorem pathChromaticRamsey_fin_two_eq_edgeRamseyNumber₂ (ℓ : Fin 2 → ℕ) :
    pathChromaticRamsey ℓ = edgeRamseyNumber₂ (pathGraph (ℓ 0)) (pathGraph (ℓ 1)) :=
  chromaticRamseySubOne_fin_two_eq_edgeRamseyNumber₂ (fun i ↦ pathGraph (ℓ i))

/-- Exact two-color asymmetric path Ramsey evaluation: for `ℓ : Fin 2 → ℕ` with `2 ≤ ℓ 0` and
`ℓ 0 ≤ ℓ 1`, we have `pathChromaticRamsey ℓ = ℓ 1 + ℓ 0 / 2 - 1`. -/
theorem pathChromaticRamsey_fin_two {ℓ : Fin 2 → ℕ} (h₂ : 2 ≤ ℓ 0) (hle : ℓ 0 ≤ ℓ 1) :
    pathChromaticRamsey ℓ = ℓ 1 + ℓ 0 / 2 - 1 := by
  rw [pathChromaticRamsey_fin_two_eq_edgeRamseyNumber₂, edgeRamseyNumber₂_pathGraph h₂ hle]

/-- Pair-notation specialization of `pathChromaticRamsey_fin_two`: for `2 ≤ l₁ ≤ l₂`,
`pathChromaticRamsey ![l₁, l₂] = l₂ + l₁ / 2 - 1`. -/
theorem pathChromaticRamsey_pair {l₁ l₂ : ℕ} (h₂ : 2 ≤ l₁) (hle : l₁ ≤ l₂) :
    pathChromaticRamsey ![l₁, l₂] = l₂ + l₁ / 2 - 1 :=
  pathChromaticRamsey_fin_two h₂ hle

private lemma sum_two_pow_fin : ∀ k : ℕ, (∑ i : Fin k, 2 ^ i.val) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [sum_two_pow_fin k]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private lemma two_pow_ge_eight {t : ℕ} (ht : 3 ≤ t) : 8 ≤ 2 ^ t :=
  calc 8 = 2 ^ 3 := rfl
    _ ≤ 2 ^ t := Nat.pow_le_pow_right zero_lt_two ht

private lemma two_pow_eq_two_mul_sub_one {t : ℕ} (ht : 1 ≤ t) : 2 ^ t = 2 * 2 ^ (t - 1) := by
  conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, mul_comm]

/-- Base-case upper bound for sorted path lengths with smallest path order at most `3`: for
`3 ≤ t`, `2 ≤ ℓ i` for all `i`, `Monotone ℓ`, and `ℓ 0 ≤ 3`, we have
`pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ`. -/
theorem pathChromaticRamsey_le_pathRamseyBound_of_le_three {t : ℕ} (ht : 3 ≤ t)
    {ℓ : Fin t → ℕ} (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (h₃ : ℓ ⟨0, Nat.zero_lt_of_lt ht⟩ ≤ 3) :
    pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ := by
  let π : Fin t → Fin 2 := fun j ↦ if j.val = 0 then 0 else 1
  let σ : Fin 2 → Fin t := fun i ↦ ⟨i.val, by omega⟩
  have hπ : Function.RightInverse σ π := fun i ↦ by fin_cases i <;> rfl
  have hmerge : pathChromaticRamsey ℓ ≤ pathChromaticRamsey (fun i : Fin 2 ↦ ℓ (σ i)) :=
    pathChromaticRamsey_le_of_rightInverse (by simp) hπ
  have h01 : ℓ (σ 0) ≤ ℓ (σ 1) := hmono (by simp [σ, Fin.le_iff_val_le_val])
  have heval : pathChromaticRamsey (fun i : Fin 2 ↦ ℓ (σ i)) = ℓ ⟨1, by omega⟩ := by
    rw [pathChromaticRamsey_fin_two (h₂ _) h01]
    have h0_le : ℓ (σ 0) ≤ 3 := h₃
    have h0_ge : 2 ≤ ℓ (σ 0) := h₂ _
    change ℓ ⟨1, by omega⟩ + ℓ (σ 0) / 2 - 1 = ℓ ⟨1, by omega⟩
    omega
  refine hmerge.trans (heval.le.trans ?_)
  rw [pathRamseyBound_def]
  have hpow := two_pow_ge_eight ht
  rw [Nat.le_div_iff_mul_le (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have htail : (2 ^ (m + 1) - 2) * ℓ ⟨1, by omega⟩ ≤
      ∑ i : Fin m, 2 ^ (Fin.succ i).val * ℓ (Fin.succ i) := by
    have h1 : ∀ i : Fin m, 2 ^ (Fin.succ i).val * ℓ ⟨1, by omega⟩ ≤
        2 ^ (Fin.succ i).val * ℓ (Fin.succ i) := fun i ↦
      Nat.mul_le_mul_left _ (hmono (by simp [Fin.le_iff_val_le_val]))
    calc (2 ^ (m + 1) - 2) * ℓ ⟨1, by omega⟩
        = (∑ i : Fin m, 2 ^ (Fin.succ i).val) * ℓ ⟨1, by omega⟩ := by
          congr 1
          have hsum : (∑ i : Fin m, 2 ^ (Fin.succ i).val) = 2 * ∑ i : Fin m, 2 ^ i.val := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_succ, Nat.pow_succ, mul_comm]
          rw [hsum, sum_two_pow_fin m, Nat.pow_succ]
          have hm1 : 2 ≤ 2 ^ m :=
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two (by omega)
          omega
      _ = ∑ i : Fin m, 2 ^ (Fin.succ i).val * ℓ ⟨1, by omega⟩ := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin m, 2 ^ (Fin.succ i).val * ℓ (Fin.succ i) :=
          Finset.sum_le_sum fun i _ ↦ h1 i
  have h0_two : 2 ≤ 2 ^ (0 : Fin (m + 1)).val * ℓ 0 := by simpa using h₂ 0
  rw [mul_comm]
  omega

/-! ### 3. Arithmetic and Rearrangement Reduction Lemmas -/

/-- If the largest coordinate `ℓ_{t-1}` is bounded above by the prefix threshold
`pathRamseyBound (prefix ℓ)` (`3 ≤ t`), then `ℓ_{t-1} ≤ pathRamseyBound ℓ`. -/
theorem last_le_pathRamseyBound_of_prefix_le {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (hpre : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤
      pathRamseyBound (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i))) :
    ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ := by
  set lt_last := ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩
  rw [pathRamseyBound_def] at hpre ⊢
  have hpow_pre : 4 ≤ 2 ^ (t - 1) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
  have hpow_t := two_pow_eq_two_mul_sub_one (Nat.one_le_of_lt ht)
  have hmul_pre : lt_last * (2 ^ (t - 1) - 2) ≤
      (∑ i : Fin (t - 1), 2 ^ i.val * ℓ (Fin.castLE (Nat.sub_le t 1) i)) - 2 :=
    (Nat.le_div_iff_mul_le (by omega)).mp hpre
  have hsplit : (∑ i : Fin t, 2 ^ i.val * ℓ i) =
      (∑ i : Fin (t - 1), 2 ^ i.val * ℓ (Fin.castLE (Nat.sub_le t 1) i)) +
        2 ^ (t - 1) * lt_last := by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at lt_last ⊢
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) rfl
  rw [Nat.le_div_iff_mul_le (by omega), hsplit]
  by_cases hlt0 : lt_last = 0
  · simp [hlt0]
  · have hpos_mul : 0 < lt_last * (2 ^ (t - 1) - 2) := Nat.mul_pos (by omega) (by omega)
    have hident : lt_last * (2 ^ t - 2) = lt_last * (2 ^ (t - 1) - 2) + 2 ^ (t - 1) * lt_last := by
      rw [hpow_t, show 2 * 2 ^ (t - 1) - 2 = (2 ^ (t - 1) - 2) + 2 ^ (t - 1) by omega,
        Nat.mul_add, mul_comm lt_last (2 ^ (t - 1))]
    rw [hident]
    omega

private lemma sum_two_pow_mul_perm_le {t : ℕ} {ℓ : Fin t → ℕ} (hmono : Monotone ℓ)
    (σ : Equiv.Perm (Fin t)) :
    ∑ r : Fin t, 2 ^ r.val * ℓ (σ r) ≤ ∑ r : Fin t, 2 ^ r.val * ℓ r := by
  let f : Fin t → ℤ := fun r ↦ ((2 ^ r.val : ℕ) : ℤ)
  let g : Fin t → ℤ := fun r ↦ (ℓ r : ℤ)
  have hf : Monotone f := fun a b hab ↦
    Int.ofNat_le.mpr (Nat.pow_le_pow_right zero_lt_two (Fin.le_iff_val_le_val.mp hab))
  have hg : Monotone g := fun a b hab ↦ Int.ofNat_le.mpr (hmono hab)
  have hZ : ∑ r : Fin t, f r * g (σ r) ≤ ∑ r : Fin t, f r * g r :=
    (hf.monovary hg).sum_mul_comp_perm_le_sum_mul
  dsimp only [f, g] at hZ
  exact_mod_cast hZ

/-- Rearrangement threshold reduction when subtracting `2 * k` from all coordinates `i ≠ j`
while keeping `ℓ' j = ℓ j` and sorting `ℓ'`. -/
theorem sorted_sub_two_mul_pathRamseyBound_le {t : ℕ} (ht : 3 ≤ t) {ℓ ℓ' : Fin t → ℕ}
    (hmono : Monotone ℓ) {k : ℕ} {j : Fin t} (hj : ℓ' j = ℓ j)
    (hi : ∀ i ≠ j, ℓ' i = ℓ i - 2 * k ∧ 2 ≤ ℓ' i) (h2j : 2 ≤ ℓ j) :
    pathRamseyBound (ℓ' ∘ Tuple.sort ℓ') ≤ pathRamseyBound ℓ - k := by
  let σ : Equiv.Perm (Fin t) := Tuple.sort ℓ'
  let r₀ : Fin t := σ.symm j
  have hpow := two_pow_ge_eight ht
  have hA_ge : 2 ≤ ∑ r : Fin t, 2 ^ r.val * ℓ' (σ r) := by
    have h0_mem : (⟨0, Nat.zero_lt_of_lt ht⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)) :=
      Finset.mem_univ _
    have h2_all : ∀ i : Fin t, 2 ≤ ℓ' i := fun i ↦ by
      by_cases hij : i = j
      · exact hij ▸ hj ▸ h2j
      · exact (hi i hij).2
    calc 2 ≤ 2 ^ (⟨0, Nat.zero_lt_of_lt ht⟩ : Fin t).val * ℓ' (σ ⟨0, Nat.zero_lt_of_lt ht⟩) := by
          simpa using h2_all _
      _ ≤ ∑ r : Fin t, 2 ^ r.val * ℓ' (σ r) :=
          Finset.single_le_sum (f := fun r : Fin t ↦ 2 ^ r.val * ℓ' (σ r))
            (fun _ _ ↦ Nat.zero_le _) h0_mem
  have hpoint : ∀ r : Fin t,
      2 ^ r.val * ℓ' (σ r) + (if r = r₀ then 0 else 2 ^ r.val * (2 * k)) =
        2 ^ r.val * ℓ (σ r) := by
    intro r
    by_cases hrr : r = r₀
    · subst hrr; simp [r₀, hj]
    · have hne : σ r ≠ j := fun hEq ↦ hrr (by rw [← σ.symm_apply_apply r, hEq])
      rcases hi (σ r) hne with ⟨hsub, hge2⟩
      have hge_2k : 2 * k ≤ ℓ (σ r) := by omega
      simp only [hrr, ↓reduceIte, ← Nat.mul_add, hsub, Nat.sub_add_cancel hge_2k]
  have hsum_eq : (∑ r : Fin t, 2 ^ r.val * ℓ' (σ r)) +
      (∑ r ∈ Finset.univ.erase r₀, 2 ^ r.val) * (2 * k) =
      ∑ r : Fin t, 2 ^ r.val * ℓ (σ r) := by
    have hite : (∑ r : Fin t, if r = r₀ then 0 else 2 ^ r.val * (2 * k)) =
        (∑ r ∈ Finset.univ.erase r₀, 2 ^ r.val) * (2 * k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      simp only [↓reduceIte, zero_add]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    rw [← hite, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hpoint r
  have herase_ge : k * (2 ^ t - 2) ≤ (∑ r ∈ Finset.univ.erase r₀, 2 ^ r.val) * (2 * k) := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) (fun r ↦ 2 ^ r.val)
      (Finset.mem_univ r₀)
    rw [sum_two_pow_fin t] at hadd
    have hr₀_pow : 2 ^ r₀.val ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
    have hpow_split := two_pow_eq_two_mul_sub_one (Nat.one_le_of_lt ht)
    have hpos_pre : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
    have hsum_lb : 2 ^ (t - 1) - 1 ≤ ∑ r ∈ Finset.univ.erase r₀, 2 ^ r.val := by omega
    have hident : k * (2 ^ t - 2) = (2 ^ (t - 1) - 1) * (2 * k) := by
      rw [hpow_split, show 2 * 2 ^ (t - 1) - 2 = 2 * (2 ^ (t - 1) - 1) by omega]
      ac_rfl
    rw [hident]
    exact Nat.mul_le_mul_right _ hsum_lb
  have htot : (∑ r : Fin t, 2 ^ r.val * ℓ' (σ r)) + k * (2 ^ t - 2) ≤
      ∑ r : Fin t, 2 ^ r.val * ℓ r :=
    calc (∑ r : Fin t, 2 ^ r.val * ℓ' (σ r)) + k * (2 ^ t - 2)
        ≤ (∑ r : Fin t, 2 ^ r.val * ℓ' (σ r)) +
            (∑ r ∈ Finset.univ.erase r₀, 2 ^ r.val) * (2 * k) :=
          Nat.add_le_add_left herase_ge _
      _ = ∑ r : Fin t, 2 ^ r.val * ℓ (σ r) := hsum_eq
      _ ≤ ∑ r : Fin t, 2 ^ r.val * ℓ r := sum_two_pow_mul_perm_le hmono σ
  change pathRamseyBound (fun r ↦ ℓ' (σ r)) ≤ pathRamseyBound ℓ - k
  rw [pathRamseyBound_def, pathRamseyBound_def]
  have hdiv : ((∑ r : Fin t, 2 ^ r.val * ℓ' (σ r)) - 2) / (2 ^ t - 2) + k ≤
      ((∑ r : Fin t, 2 ^ r.val * ℓ r) - 2) / (2 ^ t - 2) := by
    rw [← Nat.add_mul_div_right _ k (by omega : 0 < 2 ^ t - 2)]
    exact Nat.div_le_div_right (by omega)
  omega

private lemma remove_sub_two_mul_sum_le :
    ∀ (m : ℕ) {ℓ : Fin (m + 1) → ℕ} (_ : Monotone ℓ) (j : Fin (m + 1)),
      (∑ r : Fin m, 2 ^ r.val * ℓ (finPredOrderIsoSubtypeNe (Nat.succ_pos m) j r).1) +
        2 ^ m * ℓ j ≤ ∑ i : Fin (m + 1), 2 ^ i.val * ℓ i
  | 0, ℓ, _, j => by
    rw [Fin.eq_zero j]
    simp
  | m + 1, ℓ, hmono, j => by
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.val_last]
    by_cases hj_last : j = Fin.last (m + 1)
    · subst hj_last
      have hsum_eq :
          (∑ r : Fin (m + 1), 2 ^ r.val *
            ℓ (finPredOrderIsoSubtypeNe (Nat.succ_pos (m + 1)) (Fin.last (m + 1)) r).1) =
          ∑ x : Fin (m + 1), 2 ^ (Fin.castSucc x).val * ℓ (Fin.castSucc x) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hlt : r.val < (Fin.last (m + 1)).val := r.isLt
        rw [coe_finPredOrderIsoSubtypeNe_of_lt _ hlt]
        rfl
      rw [hsum_eq]
    · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj_last
      rw [Fin.sum_univ_castSucc (n := m), Fin.val_last]
      have hlast_ge : j'.castSucc.val ≤ (Fin.last m).val := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact Nat.le_of_lt_succ j'.isLt
      have hlast_eval :
          (finPredOrderIsoSubtypeNe (Nat.succ_pos (m + 1)) j'.castSucc (Fin.last m)).1 =
            Fin.last (m + 1) := by
        rw [coe_finPredOrderIsoSubtypeNe_of_le _ hlast_ge]; rfl
      have hcast_sum :
          (∑ x : Fin m, 2 ^ (Fin.castSucc x).val *
            ℓ (finPredOrderIsoSubtypeNe (Nat.succ_pos (m + 1)) j'.castSucc x.castSucc).1) =
          ∑ x : Fin m, 2 ^ x.val *
            ℓ ((finPredOrderIsoSubtypeNe (Nat.succ_pos m) j' x).1).castSucc := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Fin.val_castSucc]
        congr 2
        apply Fin.ext
        rw [Fin.val_castSucc, val_coe_finPredOrderIsoSubtypeNe, val_coe_finPredOrderIsoSubtypeNe]
        simp only [Fin.val_castSucc]
      rw [hlast_eval, hcast_sum]
      have ih := remove_sub_two_mul_sum_le m (ℓ := fun i ↦ ℓ i.castSucc)
        (fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab)) j'
      have hsum_rhs :
          (∑ i : Fin (m + 1), 2 ^ i.val * ℓ i.castSucc) =
            ∑ i : Fin (m + 1), 2 ^ (Fin.castSucc i).val * ℓ i.castSucc :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsum_rhs] at ih
      have hlj_last : ℓ j'.castSucc ≤ ℓ (Fin.last (m + 1)) := hmono (Fin.le_last _)
      have hpow_step : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have htail : 2 ^ m * ℓ (Fin.last (m + 1)) + 2 ^ m * ℓ j'.castSucc ≤
          2 ^ (m + 1) * ℓ (Fin.last (m + 1)) := by
        rw [hpow_step, Nat.add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlj_last) _
      have hj_pow : 2 ^ (m + 1) * ℓ j'.castSucc =
          2 ^ m * ℓ j'.castSucc + 2 ^ m * ℓ j'.castSucc := by
        rw [hpow_step, Nat.add_mul]
      omega

/-- Coordinate-deletion threshold reduction: if `3 ≤ t`, `2 ≤ ℓ i`, `Monotone ℓ`,
`2 * q + 2 ≤ ℓ i` for all `i ≠ j`, and `pathRamseyBound ℓ = q + ℓ j - 1`, then deleting
coordinate `j` and subtracting `2 * q` from the remaining entries yields a `(t - 1)`-tuple
whose `pathRamseyBound` is at most `ℓ j - 1`. -/
theorem remove_sub_two_mul_pathRamseyBound_le {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ) {q : ℕ} {j : Fin t}
    (hq : ∀ i ≠ j, 2 * q + 2 ≤ ℓ i) (hs : pathRamseyBound ℓ = q + ℓ j - 1) :
    pathRamseyBound
        (fun r : Fin (t - 1) ↦
          ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1 - 2 * q) ≤
      ℓ j - 1 := by
  let ℓ_rem : Fin (t - 1) → ℕ :=
    fun r ↦ ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1 - 2 * q
  have hpow := two_pow_ge_eight ht
  have hpow_pre : 4 ≤ 2 ^ (t - 1) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
  have hpow_split := two_pow_eq_two_mul_sub_one (Nat.one_le_of_lt ht)
  have hrem_ge2 : ∀ r : Fin (t - 1), 2 ≤ ℓ_rem r := fun r ↦ by
    have h := hq _ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).2
    dsimp [ℓ_rem]; omega
  have hSrem_ge2 : 2 ≤ ∑ r : Fin (t - 1), 2 ^ r.val * ℓ_rem r := by
    have h0_mem : (⟨0, by omega⟩ : Fin (t - 1)) ∈ (Finset.univ : Finset (Fin (t - 1))) :=
      Finset.mem_univ _
    calc 2 ≤ 2 ^ (⟨0, by omega⟩ : Fin (t - 1)).val * ℓ_rem ⟨0, by omega⟩ := by
          simpa using hrem_ge2 ⟨0, by omega⟩
      _ ≤ ∑ r : Fin (t - 1), 2 ^ r.val * ℓ_rem r :=
          Finset.single_le_sum (f := fun r : Fin (t - 1) ↦ 2 ^ r.val * ℓ_rem r)
            (fun _ _ ↦ Nat.zero_le _) h0_mem
  have hadd_q : (∑ r : Fin (t - 1), 2 ^ r.val * ℓ_rem r) + q * (2 ^ t - 2) =
      ∑ r : Fin (t - 1),
        2 ^ r.val * ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1 := by
    have h2q : q * (2 ^ t - 2) = ∑ r : Fin (t - 1), 2 ^ r.val * (2 * q) := by
      rw [← Finset.sum_mul, sum_two_pow_fin (t - 1), hpow_split,
        show 2 * 2 ^ (t - 1) - 2 = 2 * (2 ^ (t - 1) - 1) by omega]
      ac_rfl
    rw [h2q, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hge : 2 * q ≤ ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1 := by
      have := hq _ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).2; omega
    dsimp [ℓ_rem]
    rw [← Nat.mul_add, Nat.sub_add_cancel hge]
  have hsum_bound : (∑ r : Fin (t - 1),
      2 ^ r.val * ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1) +
      2 ^ (t - 1) * ℓ j ≤ ∑ i : Fin t, 2 ^ i.val * ℓ i := by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    exact remove_sub_two_mul_sum_le m hmono j
  have hs_lt : (∑ i : Fin t, 2 ^ i.val * ℓ i) - 2 < (q + ℓ j) * (2 ^ t - 2) := by
    rw [pathRamseyBound_def] at hs
    have hj2 : 2 ≤ ℓ j := h₂ j
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have hstrict : (∑ r : Fin (t - 1), 2 ^ r.val * ℓ_rem r) - 2 <
      ℓ j * (2 ^ (t - 1) - 2) := by
    have h1 : ((∑ r : Fin (t - 1), 2 ^ r.val * ℓ_rem r) - 2) +
        q * (2 ^ t - 2) + 2 ^ (t - 1) * ℓ j ≤
        (∑ i : Fin t, 2 ^ i.val * ℓ i) - 2 := by omega
    have h2 : (q + ℓ j) * (2 ^ t - 2) =
        q * (2 ^ t - 2) + 2 ^ (t - 1) * ℓ j + ℓ j * (2 ^ (t - 1) - 2) := by
      calc (q + ℓ j) * (2 ^ t - 2)
          = q * (2 ^ t - 2) + ℓ j * (2 ^ t - 2) := Nat.add_mul _ _ _
        _ = q * (2 ^ t - 2) + (2 ^ (t - 1) * ℓ j + ℓ j * (2 ^ (t - 1) - 2)) := by
            congr 1
            rw [hpow_split, show 2 * 2 ^ (t - 1) - 2 = 2 ^ (t - 1) + (2 ^ (t - 1) - 2) by omega,
              Nat.mul_add, mul_comm (ℓ j) (2 ^ (t - 1))]
        _ = q * (2 ^ t - 2) + 2 ^ (t - 1) * ℓ j + ℓ j * (2 ^ (t - 1) - 2) := (add_assoc _ _ _).symm
    omega
  change pathRamseyBound ℓ_rem ≤ ℓ j - 1
  rw [pathRamseyBound_def]
  have hlt_div : ((∑ r : Fin (t - 1), 2 ^ r.val * ℓ_rem r) - 2) / (2 ^ (t - 1) - 2) < ℓ j :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr hstrict
  omega

end Papers.arxiv_2101_00779

end
