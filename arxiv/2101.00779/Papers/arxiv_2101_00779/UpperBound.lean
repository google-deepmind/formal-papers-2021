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

public import Papers.arxiv_2101_00779.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.Ramsey.PathRamsey
import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2101_00779.UpperBoundReductions
import Papers.arxiv_2101_00779.UpperBoundSurgery

/-!
# Asymmetric $(t-1)$-Chromatic Path Ramsey Upper Bound

This module completes the inductive upper bound from Matija Bucić and Amir Khamseh, *The
$(t-1)$-chromatic Ramsey number for paths* (`arXiv:2101.00779v2`, Section 2 and Subsection 3.2),
building on `Papers.arxiv_2101_00779.UpperBoundReductions` and
`Papers.arxiv_2101_00779.UpperBoundSurgery`.

For $t \ge 3$ and sorted path orders $2 \le \ell_1 \le \dots \le \ell_t$, when
$\ell_t < p(\ell_1, \dots, \ell_{t-1})$ we prove that the asymmetric $(t-1)$-chromatic path Ramsey
number $p(\ell_1, \dots, \ell_t)$ (`Papers.arxiv_2101_00779.pathChromaticRamsey`) is bounded
above by the weighted floor threshold
$$s(\ell_1, \dots, \ell_t) =
  \left\lfloor \frac{\sum_{i=0}^{t-1} 2^i \ell_{i+1} - 2}{2^t - 2} \right\rfloor$$
(`Papers.arxiv_2101_00779.pathRamseyBound`), together with the unconditional maximum bound
$p(\ell_1, \dots, \ell_t) \le \max\{s(\ell_1, \dots, \ell_t), \ell_t\}$ for all $t \ge 2$ and the
full cycle-partition and maximum-degree rotation forcing statements.

## Main declarations

- `Papers.arxiv_2101_00779.pathChromaticRamsey_le_max_pathRamseyBound`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_le_pathRamseyBound`,
  `Papers.arxiv_2101_00779.last_le_pathRamseyBound`:
  unconditional upper bound $\max\{s(\ell), \ell_t\}$ for $t \ge 2$, the main upper bound
  $p(\ell) \le s(\ell)$ when $\ell_t < p(\ell_1, \dots, \ell_{t-1})$, and the inequality
  $\ell_t \le s(\ell)$.
- `Papers.arxiv_2101_00779.pathChromaticRamsey_sub_two_mul_le_max`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max_of_forall_ne`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max`:
  inductive path-length reduction estimates via tuple sorting and the rearrangement inequality, and
  coordinate-deletion reduction when $s(\ell) = q + \ell_j - 1$.
- `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_cycleGraph`,
  `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_exists_isCycle`,
  `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_max_degree_induce_compl`:
  color-avoiding cycle-partition and maximum-degree path-rotation forcing theorems on
  $K_{s(\ell)}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.00779v2`):

- Subsection 3.2, Eq. (1):
  `Papers.arxiv_2101_00779.pathChromaticRamsey_le_max_pathRamseyBound`.
- Subsection 3.2, Theorem 3.4:
  `Papers.arxiv_2101_00779.pathChromaticRamsey_le_pathRamseyBound`.
- Subsection 3.2, Claim 3.5:
  `Papers.arxiv_2101_00779.last_le_pathRamseyBound`.
- Subsection 3.2, Claim 3.6:
  `Papers.arxiv_2101_00779.pathChromaticRamsey_sub_two_mul_le_max`.
- Subsection 3.2, Claim 3.7:
  `Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max_of_forall_ne`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max`.
- Subsection 3.2, Claim 3.8:
  `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_cycleGraph`,
  `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_exists_isCycle`.
- Subsection 3.2, Claim 3.9:
  `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_max_degree_induce_compl`.
-/

public section

namespace Papers.arxiv_2101_00779

open SimpleGraph

private lemma fin_zero_le {t : ℕ} (ht : 1 ≤ t) (i : Fin t) : (⟨0, ht⟩ : Fin t) ≤ i :=
  Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val)

private lemma fin_le_last {t : ℕ} (ht : 1 ≤ t) (i : Fin t) :
    i ≤ ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ :=
  Fin.le_iff_val_le_val.mpr (by dsimp; omega)

/-! ### Inductive Proof of the Main Upper Bound and Unconditional Claims -/

private lemma prefix_bound_of_lt {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)))
    (ih_pre : ∀ (ht4 : 4 ≤ t) (ℓ_pre : Fin (t - 1) → ℕ),
      (∀ r, 2 ≤ ℓ_pre r) → Monotone ℓ_pre →
      ℓ_pre ⟨t - 1 - 1, by omega⟩ <
        pathChromaticRamsey (fun r : Fin (t - 1 - 1) ↦ ℓ_pre (Fin.castLE (by omega) r)) →
      pathChromaticRamsey ℓ_pre ≤ pathRamseyBound ℓ_pre) :
    ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ := by
  let ℓ_pre : Fin (t - 1) → ℕ := fun i ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)
  have hpre_bound : pathChromaticRamsey ℓ_pre ≤ pathRamseyBound ℓ_pre := by
    by_cases ht_eq3 : t = 3
    · subst ht_eq3
      have hle_pre : ℓ_pre 0 ≤ ℓ_pre 1 := hmono (by decide)
      rw [pathChromaticRamsey_fin_two (h₂ _) hle_pre, pathRamseyBound_fin_two (h₂ _)]
    · have ht4 : 4 ≤ t := by omega
      have hlt_pre : ℓ_pre ⟨t - 1 - 1, by omega⟩ <
          pathChromaticRamsey (fun r : Fin (t - 1 - 1) ↦ ℓ_pre (Fin.castLE (by omega) r)) := by
        have hle_last : ℓ_pre ⟨t - 1 - 1, by omega⟩ ≤
            ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ :=
          hmono (fin_le_last (Nat.one_le_of_lt ht) _)
        exact lt_of_le_of_lt hle_last
          (lt_of_lt_of_le hlt (pathChromaticRamsey_le_prefix' (by omega) ℓ_pre))
      exact ih_pre ht4 ℓ_pre (fun _ ↦ h₂ _)
        (fun a b hab ↦ hmono (Fin.le_iff_val_le_val.mpr hab)) hlt_pre
  exact last_le_pathRamseyBound_of_prefix_le ht (hlt.le.trans hpre_bound)

private lemma upper_and_eq1_induction :
    ∀ (t : ℕ) (ht2 : 2 ≤ t),
      (∀ ℓ : Fin t → ℕ, (∀ i, 2 ≤ ℓ i) → Monotone ℓ →
        pathChromaticRamsey ℓ ≤
          max (pathRamseyBound ℓ)
            (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht2) Nat.zero_lt_one⟩)) ∧
      (∀ ht3 : 3 ≤ t, ∀ ℓ : Fin t → ℕ, (∀ i, 2 ≤ ℓ i) → Monotone ℓ →
        ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩ <
          pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) →
        pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t iht =>
    intro ht2
    by_cases ht_eq2 : t = 2
    · subst ht_eq2
      refine ⟨fun ℓ h₂ hmono ↦ ?_, fun ht3 ↦ absurd ht3 (by decide)⟩
      have hle : ℓ 0 ≤ ℓ 1 := hmono (by decide)
      rw [pathChromaticRamsey_fin_two (h₂ 0) hle, pathRamseyBound_fin_two (h₂ 0)]
      exact le_max_left _ _
    · have ht3 : 3 ≤ t := by omega
      have heq1_pred : ∀ ℓ_rem : Fin (t - 1) → ℕ, (∀ r, 2 ≤ ℓ_rem r) → Monotone ℓ_rem →
          pathChromaticRamsey ℓ_rem ≤ max (pathRamseyBound ℓ_rem) (ℓ_rem ⟨t - 2, by omega⟩) := by
        intro ℓ_rem h2_rem hmono_rem
        convert (iht (t - 1) (by omega) (by omega)).1 ℓ_rem h2_rem hmono_rem using 3
      have hupper_step : ∀ S : ℕ, ∀ ℓ : Fin t → ℕ, ∑ i, ℓ i = S →
          (∀ i, 2 ≤ ℓ i) → Monotone ℓ →
          (pathChromaticRamsey ℓ ≤
            max (pathRamseyBound ℓ)
              (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩)) ∧
          (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩ <
            pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) →
            pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ) := by
        intro S
        induction S using Nat.strongRecOn with
        | ind S ihS =>
          intro ℓ hS_eq h₂ hmono
          suffices hmain :
              ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩ <
                pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) →
                pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ by
            refine ⟨?_, hmain⟩
            by_cases hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩ <
                pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i))
            · exact (hmain hlt).trans (le_max_left _ _)
            · exact (pathChromaticRamsey_le_prefix' ht3 ℓ).trans
                ((not_lt.mp hlt).trans (le_max_right _ _))
          intro hlt
          by_cases h0_le3 : ℓ ⟨0, Nat.zero_lt_of_lt ht3⟩ ≤ 3
          · exact pathChromaticRamsey_le_pathRamseyBound_of_le_three ht3 h₂ hmono h0_le3
          · classical
            have h₄ : ∀ r, 4 ≤ ℓ r := fun r ↦ by
              have := hmono (fin_zero_le (Nat.zero_lt_of_lt ht3) r); omega
            have hs_ge := prefix_bound_of_lt ht3 h₂ hmono hlt
              (fun ht4 ℓ_pre h2p hmp hltp ↦
                (iht (t - 1) (by omega) (by omega)).2 (by omega) ℓ_pre h2p hmp hltp)
            have heq1 : ∀ ℓ'' : Fin t → ℕ, (∀ r, 2 ≤ ℓ'' r) → Monotone ℓ'' →
                ∑ r, ℓ'' r < ∑ r, ℓ r →
                pathChromaticRamsey ℓ'' ≤
                  max (pathRamseyBound ℓ'')
                    (ℓ'' ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩) :=
              fun ℓ'' h2'' hmono'' hsum_lt ↦
                (ihS (∑ r, ℓ'' r) (hS_eq ▸ hsum_lt) ℓ'' rfl h2'' hmono'').1
            rw [pathChromaticRamsey_le_iff (by simp; omega), isAvoidColorRamsey_top_iff]
            intro C
            let s := pathRamseyBound ℓ
            have hs_pos : 4 ≤ s := (h₄ _).trans hs_ge
            have huniv_ne : (Finset.univ : Finset (Fin s × Fin t)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
            obtain ⟨⟨x, i⟩, -, hmax_pair⟩ := Finset.exists_max_image Finset.univ
              (fun p : Fin s × Fin t ↦ (C.labelGraph p.2).degree p.1) huniv_ne
            have hmax : ∀ (y : Fin s) (c : Fin t),
                (C.labelGraph c).degree y ≤ (C.labelGraph i).degree x :=
              fun y c ↦ hmax_pair (y, c) (Finset.mem_univ _)
            let Sset : Finset (Fin s) := Finset.univ.erase x
            have hSset_card : Sset.card = s - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
            have hSset_coe : (Sset : Set (Fin s)) = ({x}ᶜ : Set (Fin s)) := by
              ext y; simp [Sset]
            by_cases hli_le : ℓ i ≤ s - 1
            · let ℓ' : Fin t → ℕ := fun r ↦ if r = i then ℓ i else ℓ r - 2
              have hrem := claim_removal_aux ht3 h₂ hmono heq1 (k := 1) (j := i) (ℓ' := ℓ')
                le_rfl (by simp [ℓ'])
                (fun r hr ↦ ⟨by simp [ℓ', hr], by have := h₄ r; simp [ℓ', hr]; omega⟩)
              have hmax_le : max (Finset.univ.sup ℓ') (pathRamseyBound ℓ - 1) ≤ Sset.card := by
                rw [hSset_card]
                refine max_le (Finset.sup_le fun r _ ↦ ?_) le_rfl
                by_cases hri : r = i
                · subst hri; simp [ℓ', hli_le]
                · simp only [ℓ', hri, ↓reduceIte]
                  have hr_last := hmono (fin_le_last (Nat.one_le_of_lt ht3) r)
                  omega
              obtain ⟨j, hjS⟩ := exists_fin_isContained_induce_compl (by omega) C (S := Sset)
                (hrem.trans hmax_le)
              by_cases hji : j = i
              · subst hji
                rw [show ℓ' j = ℓ j by simp [ℓ']] at hjS
                exact ⟨j, hjS.trans (Copy.induce _ _).isContained⟩
              · rw [show ℓ' j = ℓ j - 2 by simp [ℓ', hji], hSset_coe] at hjS
                exact claim_max_degree_aux ht3 h₄ hmono hs_ge heq1 heq1_pred C hmax hji hjS
            · have hi_le_last := hmono (fin_le_last (Nat.one_le_of_lt ht3) i)
              have hli_eq : ℓ i = pathRamseyBound ℓ := by omega
              have hs_eq : pathRamseyBound ℓ = 1 + ℓ i - 1 := by omega
              have hind := claim_induction_aux ht3 h₂ hmono heq1_pred (q := 1) (j := i)
                (fun r _ ↦ by have := h₄ r; omega) hs_eq
              have hmax_le :
                  max (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht3) Nat.zero_lt_one⟩ - 2 * 1)
                    (ℓ i - 1) ≤ Sset.card := by rw [hSset_card]; omega
              obtain ⟨j, hji, hjS⟩ := exists_subtype_ne_isContained_induce_compl ht3 C
                (f := fun r ↦ ℓ r - 2) (S := Sset) i
                (by simpa only [Nat.mul_one] using (hind.trans hmax_le))
              rw [hSset_coe] at hjS
              exact claim_max_degree_aux ht3 h₄ hmono hs_ge heq1 heq1_pred C hmax hji hjS
      exact ⟨fun ℓ h₂ hmono ↦ (hupper_step (∑ i, ℓ i) ℓ rfl h₂ hmono).1,
        fun _ ℓ h₂ hmono hlt ↦ (hupper_step (∑ i, ℓ i) ℓ rfl h₂ hmono).2 hlt⟩

/-- Unconditional upper bound for sorted path lengths (`2 ≤ t`):
`pathChromaticRamsey ℓ ≤ max (pathRamseyBound ℓ) (ℓ ⟨t - 1, ...⟩)`. -/
theorem pathChromaticRamsey_le_max_pathRamseyBound {t : ℕ} (ht : 2 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ) :
    pathChromaticRamsey ℓ ≤
      max (pathRamseyBound ℓ) (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩) :=
  (upper_and_eq1_induction t ht).1 ℓ h₂ hmono

/-- Main asymmetric path chromatic Ramsey upper bound: for `3 ≤ t` and sorted path orders
`2 ≤ ℓ_0 ≤ ⋯ ≤ ℓ_{t-1}` satisfying `ℓ_{t-1} < pathChromaticRamsey (prefix ℓ)`, we have
`pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ`. -/
theorem pathChromaticRamsey_le_pathRamseyBound {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i))) :
    pathChromaticRamsey ℓ ≤ pathRamseyBound ℓ :=
  (upper_and_eq1_induction t (by omega)).2 ht ℓ h₂ hmono hlt

/-- When `3 ≤ t`, `2 ≤ ℓ i` for all `i`, `Monotone ℓ`, and
`ℓ_{t-1} < pathChromaticRamsey (prefix ℓ)`, the largest target length satisfies
`ℓ_{t-1} ≤ pathRamseyBound ℓ`. -/
theorem last_le_pathRamseyBound {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i))) :
    ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ :=
  prefix_bound_of_lt ht h₂ hmono hlt
    (fun _ _ h2p hmp hltp ↦ pathChromaticRamsey_le_pathRamseyBound (by omega) h2p hmp hltp)

/-- Path-length removal estimate: if `3 ≤ t`, `2 ≤ ℓ i`, `Monotone ℓ`, `1 ≤ k`, `ℓ' j = ℓ j`, and
`ℓ' i = ℓ i - 2 * k ≥ 2` for all `i ≠ j`, then
`pathChromaticRamsey ℓ' ≤ max (Finset.univ.sup ℓ') (pathRamseyBound ℓ - k)`. -/
theorem pathChromaticRamsey_sub_two_mul_le_max {t : ℕ} (ht : 3 ≤ t) {ℓ ℓ' : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ) {k : ℕ} (hk : 1 ≤ k) {j : Fin t}
    (hj : ℓ' j = ℓ j) (hi : ∀ i ≠ j, ℓ' i = ℓ i - 2 * k ∧ 2 ≤ ℓ' i) :
    pathChromaticRamsey ℓ' ≤ max (Finset.univ.sup ℓ') (pathRamseyBound ℓ - k) :=
  claim_removal_aux ht h₂ hmono
    (fun _ h2'' hmono'' _ ↦ pathChromaticRamsey_le_max_pathRamseyBound (by omega) h2'' hmono'')
    hk hj hi

/-- Coordinate-deletion path-length reduction assuming `2 * q + 2 ≤ ℓ i` only on `i ≠ j`: if
`3 ≤ t`, `2 ≤ ℓ i`, `Monotone ℓ`, and `pathRamseyBound ℓ = q + ℓ j - 1`, then deleting coordinate
`j` and subtracting `2 * q` from the remaining lengths yields a `(t - 1)`-color path Ramsey number
at most `max (ℓ_{t-1} - 2 * q) (ℓ j - 1)`. -/
theorem pathChromaticRamsey_remove_sub_two_mul_le_max_of_forall_ne {t : ℕ} (ht : 3 ≤ t)
    {ℓ : Fin t → ℕ} (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ) {q : ℕ} {j : Fin t}
    (hq : ∀ i ≠ j, 2 * q + 2 ≤ ℓ i) (hs : pathRamseyBound ℓ = q + ℓ j - 1) :
    pathChromaticRamsey
        (fun i : Fin (t - 1) ↦ ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j i).1 - 2 * q) ≤
      max (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ - 2 * q) (ℓ j - 1) :=
  claim_induction_aux ht h₂ hmono
    (fun _ h2_rem hmono_rem ↦
      pathChromaticRamsey_le_max_pathRamseyBound (by omega) h2_rem hmono_rem)
    hq hs

/-- Coordinate-deletion path-length reduction when `2 * q + 2 ≤ ℓ 0`, `Monotone ℓ`, and
`pathRamseyBound ℓ = q + ℓ j - 1`. -/
theorem pathChromaticRamsey_remove_sub_two_mul_le_max {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    {q : ℕ} (hq : 2 * q + 2 ≤ ℓ ⟨0, Nat.zero_lt_of_lt ht⟩) (hmono : Monotone ℓ) {j : Fin t}
    (hs : pathRamseyBound ℓ = q + ℓ j - 1) :
    pathChromaticRamsey
        (fun i : Fin (t - 1) ↦ ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j i).1 - 2 * q) ≤
      max (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ - 2 * q) (ℓ j - 1) :=
  pathChromaticRamsey_remove_sub_two_mul_le_max_of_forall_ne ht
    (fun i ↦ by have := hmono (fin_zero_le (Nat.zero_lt_of_lt ht) i); omega)
    hmono (fun i _ ↦ hq.trans (hmono (fin_zero_le (Nat.zero_lt_of_lt ht) i))) hs

/-- Color-avoiding cycle-partition forcing (`cycleGraph` form): in any `t`-edge-labeling `C` of
`K_{pathRamseyBound ℓ}` (`3 ≤ t`, `2 ≤ ℓ i`, `Monotone ℓ`, and
`ℓ_{t-1} < pathChromaticRamsey (prefix ℓ)`), if `(C.labelGraph j)ᶜ` contains
`cycleGraph (ℓ j - 1)`, then `(C.labelGraph j')ᶜ` contains `pathGraph (ℓ j')` for some `j'`. -/
theorem exists_avoidColor_pathGraph_of_cycleGraph {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)))
    (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin t)) {j : Fin t}
    (hc : cycleGraph (ℓ j - 1) ⊑ (C.labelGraph j)ᶜ) :
    ∃ j' : Fin t, pathGraph (ℓ j') ⊑ (C.labelGraph j')ᶜ := by
  by_cases h0 : ℓ ⟨0, Nat.zero_lt_of_lt ht⟩ ≤ 3
  · have hle := pathChromaticRamsey_le_pathRamseyBound_of_le_three ht h₂ hmono h0
    exact isAvoidColorRamsey_top_iff.mp ((pathChromaticRamsey_le_iff (by simp; omega)).mp hle) C
  · have h₄ : ∀ i, 4 ≤ ℓ i := fun i ↦ by
      have := hmono (fin_zero_le (Nat.zero_lt_of_lt ht) i); omega
    exact claim_cycle_aux ht h₄ hmono (last_le_pathRamseyBound ht h₂ hmono hlt)
      (fun _ h2'' hmono'' _ ↦ pathChromaticRamsey_le_max_pathRamseyBound (by omega) h2'' hmono'')
      (fun _ h2_rem hmono_rem ↦
        pathChromaticRamsey_le_max_pathRamseyBound (by omega) h2_rem hmono_rem)
      C hc

/-- Color-avoiding cycle-partition forcing (`Walk.IsCycle` form): in any `t`-edge-labeling `C` of
`K_{pathRamseyBound ℓ}` (`3 ≤ t`, `2 ≤ ℓ i`, `Monotone ℓ`, and
`ℓ_{t-1} < pathChromaticRamsey (prefix ℓ)`), if `(C.labelGraph j)ᶜ` has a simple cycle walk of
length `ℓ j - 1`, then `(C.labelGraph j')ᶜ` contains `pathGraph (ℓ j')` for some color `j'`. -/
theorem exists_avoidColor_pathGraph_of_exists_isCycle {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)))
    (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin t)) {j : Fin t}
    {v : Fin (pathRamseyBound ℓ)} {c : ((C.labelGraph j)ᶜ).Walk v v}
    (hc : c.IsCycle) (hlen : c.length = ℓ j - 1) :
    ∃ j' : Fin t, pathGraph (ℓ j') ⊑ (C.labelGraph j')ᶜ :=
  exists_avoidColor_pathGraph_of_cycleGraph ht h₂ hmono hlt C
    ((cycleGraph_isContained_iff (by have := hc.three_le_length; omega)).mpr ⟨v, c, hc, hlen⟩)

/-- Maximum-degree color-avoiding path-rotation forcing: in any `t`-edge-labeling `C` of
`K_{pathRamseyBound ℓ}` (`3 ≤ t`, `2 ≤ ℓ i`, `Monotone ℓ`, and
`ℓ_{t-1} < pathChromaticRamsey (prefix ℓ)`), if `(x, i)` achieves the maximum monochromatic degree
of `C` and `((C.labelGraph j)ᶜ)` induced on `{x}ᶜ` contains `pathGraph (ℓ j - 2)` for some `j ≠ i`,
then `(C.labelGraph j')ᶜ` contains `pathGraph (ℓ j')` for some color `j'`. -/
theorem exists_avoidColor_pathGraph_of_max_degree_induce_compl {t : ℕ} (ht : 3 ≤ t)
    {ℓ : Fin t → ℕ} (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (hlt : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)))
    (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin t))
    {x : Fin (pathRamseyBound ℓ)} {i j : Fin t}
    (hmax : ∀ (y : Fin (pathRamseyBound ℓ)) (k : Fin t),
      (C.labelGraph k).degree y ≤ (C.labelGraph i).degree x)
    (hne : j ≠ i)
    (hp : pathGraph (ℓ j - 2) ⊑
      ((C.labelGraph j)ᶜ).induce ({x}ᶜ : Set (Fin (pathRamseyBound ℓ)))) :
    ∃ j' : Fin t, pathGraph (ℓ j') ⊑ (C.labelGraph j')ᶜ := by
  by_cases h0 : ℓ ⟨0, Nat.zero_lt_of_lt ht⟩ ≤ 3
  · have hle := pathChromaticRamsey_le_pathRamseyBound_of_le_three ht h₂ hmono h0
    exact isAvoidColorRamsey_top_iff.mp ((pathChromaticRamsey_le_iff (by simp; omega)).mp hle) C
  · have h₄ : ∀ r, 4 ≤ ℓ r := fun r ↦ by
      have := hmono (fin_zero_le (Nat.zero_lt_of_lt ht) r); omega
    exact claim_max_degree_aux ht h₄ hmono (last_le_pathRamseyBound ht h₂ hmono hlt)
      (fun _ h2'' hmono'' _ ↦ pathChromaticRamsey_le_max_pathRamseyBound (by omega) h2'' hmono'')
      (fun _ h2_rem hmono_rem ↦
        pathChromaticRamsey_le_max_pathRamseyBound (by omega) h2_rem hmono_rem)
      C hmax hne hp

end Papers.arxiv_2101_00779

end
