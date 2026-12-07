module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.ForestMahonian
public import Papers.arxiv_2110_13906.DualDiagrams

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Base-Case Bijection `\mathsc{cda}` (`k = 1`), Key Hook Lemma, and Joint Mahonian Equidistribution

This module proves Lemma 2.2, bijectivity of `\mathsc{dual}`
(`dualEquiv`), Lemma 2.1 and its upper-endpoint companion, repaired
Theorem 2.4 together with the refutation of the literal `a_i - b_i` sign typo,
and Theorem 1.1.

All results are proved under standard Lean axioms.

## Main declarations

* `key_lemma_hookLength`, `key_lemma_leftHookLength`, `key_lemma_rightHookLength`: Lemma 2.2.
* `dualOfArch_injective`, `dualEquiv`: bijectivity of `\mathsc{dual} : \mathcal{A}_n ≃
  \mathcal{D}_n`.
* `lemma_helpful_tfae`, `rightEnd_eq_iff_covers`: Lemma 2.1 and its
  upper-endpoint companion.
* `cdaEquiv`, `cda`, `thm_kone`, `minFactorizations_two_nonempty`, `thm_kone_literal_sign_false`:
  `\mathsc{cda} : \mathcal{F}_n ≃ \mathcal{R}_n`, Theorem 2.4, and refutation
  of the literal `a_i - b_i` sign typo.
* `oldIrvRatEquiv`, `thm_oldirvrat`, `sum_minFactorizations_area_coarea`: Theorem 1.1.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`):
  Theorem 1.1, Lemma 2.1, Lemma 2.2, and Theorem 2.4.

## Formalization notes

* Theorem 2.4 (`kparking.tex:914`, repeated in Example 2.5 at `kparking.tex:940`) writes
  `h(i) = a_i - b_i` where `a_i < b_i` under the standing least-element-first transposition
  convention (`kparking.tex:234`), whereas two lines below (`kparking.tex:922`) and in Theorem 1.2
  (`kparking.tex:477`) the authors write the intended positive difference `h(i) = b_i - a_i`. We
  prove the repaired formula in `thm_kone` and refute the literal `a_i - b_i` sign in
  `thm_kone_literal_sign_false`; see `Papers/arxiv_2110_13906/README.md`.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Proof of Lemma 2.2 and Bijectivity of `\mathsc{dual}` -/

/-- **Lemma 2.2 (hook length)**: For `A : ArchDiagram n`,
`D = dualOfArch A`, and `F = cayleyEquiv n (dualToTree D)`, vertex `i` of `F` has hook length
`h(i) = r(i) - l(i)`. -/
theorem key_lemma_hookLength {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    (cayleyEquiv n (dualToTree (dualOfArch A))).2.hookLength i =
      (A.rightEnd i).1 - (A.leftEnd i).1 := by
  classical
  rw [cayleyEquiv_dualToTree_dualOfArch, SimpleGraph.IsRootedForest.hookLength_def,
    ← A.ncard_span i]
  have hspan : A.span i = ((Finset.univ.filter fun x : Fin (n + 1) ↦ x ∈ A.span i) :
      Set (Fin (n + 1))) := by ext x; simp
  rw [hspan, Set.ncard_coe_finset]
  refine Finset.card_bij (fun k _ ↦ regionBelow A k)
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ regionBelow_injective A h) (fun x hx ↦ ?_)
  · rw [SimpleGraph.IsRootedForest.mem_hook, hasseForest_isAncestor_iff] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (regionBelow_mem_span_iff A i k).mpr hk⟩
  · have hxi := (Finset.mem_filter.mp hx).2
    have hxne : x ≠ Fin.last n := (lt_of_lt_of_le ((A.mem_span i x).mp hxi).2 (Fin.le_last _)).ne
    let rb : Fin n → {y : Fin (n + 1) // y ≠ Fin.last n} :=
      fun j ↦ ⟨regionBelow A j, (regionBelow_lt_last A j).ne⟩
    have hrb_inj : Function.Injective rb :=
      fun _ _ h ↦ regionBelow_injective A (congrArg Subtype.val h)
    have hcard : Fintype.card (Fin n) = Fintype.card {y : Fin (n + 1) // y ≠ Fin.last n} := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_eq]
      omega
    obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card rb).mpr ⟨hrb_inj, hcard⟩).2
      ⟨x, hxne⟩
    have hxk : regionBelow A k = x := congrArg Subtype.val hk
    have hk_sub : A.span k ⊆ A.span i := (regionBelow_mem_span_iff A i k).mp (hxk ▸ hxi)
    exact ⟨k,
      (hasseForest A).2.mem_hook i k |>.mpr ((hasseForest_isAncestor_iff A i k).mpr hk_sub), hxk⟩

/-- **Lemma 2.2 (left hook length)**: For `A : ArchDiagram n`,
`D = dualOfArch A`, and `F = cayleyEquiv n (dualToTree D)`, vertex `i` of `F` satisfies
`h_L(i) = d(\bar{i}) - l(i)`. -/
theorem key_lemma_leftHookLength {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    (cayleyEquiv n (dualToTree (dualOfArch A))).2.leftHookLength i =
      (dualChildEnd (dualOfArch A) i).1 - (A.leftEnd i).1 := by
  classical
  rw [cayleyEquiv_dualToTree_dualOfArch, dualChildEnd_dualOfArch,
    SimpleGraph.IsRootedForest.leftHookLength_def]
  let d := regionBelow A i
  let C_L := ((hasseForest A).2.children i).filter (· < i)
  have hmem_CL : ∀ j : Fin n, j ∈ C_L ↔ A.Covers i j ∧ A.rightEnd j ≤ d := fun j ↦ by
    simp only [C_L, Finset.mem_filter, SimpleGraph.IsRootedForest.mem_children,
      hasseForest_isChild_iff]
    exact and_congr_right fun hc ↦ (A.covers_lt_iff_rightEnd_le_regionBelow hc).1
  have hterm : ∀ j ∈ C_L, (hasseForest A).2.hookLength j =
      (Finset.Ico (A.leftEnd j) (A.rightEnd j)).card := fun j _ ↦ by
    rw [← cayleyEquiv_dualToTree_dualOfArch A, key_lemma_hookLength A j, Fin.card_Ico]
  rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion (fun j₁ hj₁ j₂ hj₂ hne ↦ by
    have hdj := A.disjoint_of_covers ((hmem_CL j₁).mp hj₁).1 ((hmem_CL j₂).mp hj₂).1 hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp hdj
      (by simpa [ArchDiagram.mem_span] using hx₁) (by simpa [ArchDiagram.mem_span] using hx₂))]
  have hbiU : C_L.biUnion (fun j ↦ Finset.Ico (A.leftEnd j) (A.rightEnd j)) =
      Finset.Ico (A.leftEnd i) d := by
    obtain ⟨hcov, _, _⟩ := arch_left_children_partition A i
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, hlx, hxr⟩
      obtain ⟨hc, hrd⟩ := (hmem_CL j).mp hj
      exact ⟨le_trans ((A.span_subset_iff j i).mp hc.ssubset.subset).1 hlx, lt_of_lt_of_le hxr hrd⟩
    · rintro ⟨hlx, hxd⟩
      obtain ⟨k, hkQ, hxk⟩ := hcov x hlx hxd
      obtain ⟨hxk₁, hxk₂⟩ := (A.mem_span k x).mp hxk
      exact ⟨k, (hmem_CL k).mpr hkQ, hxk₁, hxk₂⟩
  rw [hbiU, Fin.card_Ico]

/-- **Lemma 2.2 (right hook length)**: For `A : ArchDiagram n`,
`D = dualOfArch A`, and `F = cayleyEquiv n (dualToTree D)`, vertex `i` of `F` satisfies
`h_R(i) = r(i) - d(\bar{i}) - 1`. -/
theorem key_lemma_rightHookLength {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    (cayleyEquiv n (dualToTree (dualOfArch A))).2.rightHookLength i =
      (A.rightEnd i).1 - (dualChildEnd (dualOfArch A) i).1 - 1 := by
  have htot := (cayleyEquiv n (dualToTree (dualOfArch A))).2
    |>.hookLength_eq_leftHookLength_add_rightHookLength_add_one i
  rw [key_lemma_hookLength A i, key_lemma_leftHookLength A i, dualChildEnd_dualOfArch] at htot
  rw [dualChildEnd_dualOfArch]
  obtain ⟨hd₁, hd₂⟩ := (A.mem_span i _).mp (regionBelow_mem_and_uncovered A i).1
  have := Fin.le_def.mp hd₁
  have := Fin.lt_def.mp hd₂
  omega

/-- `dualOfArch : ArchDiagram n → DualDiagram n` is injective (since `A.leftEnd` and `A.rightEnd`
are uniquely recovered from `dualChildEnd`, `leftHookLength`, and `rightHookLength` via Lemma 2.2).
-/
theorem dualOfArch_injective (n : ℕ) : Function.Injective (dualOfArch (n := n)) := by
  intro A₁ A₂ hD
  have hrec : ∀ (A : ArchDiagram n) (i : Fin n),
      (A.leftEnd i).1 = (dualChildEnd (dualOfArch A) i).1 -
          (cayleyEquiv n (dualToTree (dualOfArch A))).2.leftHookLength i ∧
        (A.rightEnd i).1 = (dualChildEnd (dualOfArch A) i).1 +
          (cayleyEquiv n (dualToTree (dualOfArch A))).2.rightHookLength i + 1 := by
    intro A i
    have hL := key_lemma_leftHookLength A i
    have hR := key_lemma_rightHookLength A i
    rw [dualChildEnd_dualOfArch] at hL hR ⊢
    obtain ⟨hd₁, hd₂⟩ := (A.mem_span i _).mp (regionBelow_mem_and_uncovered A i).1
    have := Fin.le_def.mp hd₁
    have := Fin.lt_def.mp hd₂
    exact ⟨by omega, by omega⟩
  refine ArchDiagram.ext (funext fun i ↦ Fin.ext ?_) (funext fun i ↦ Fin.ext ?_)
  · rw [(hrec A₁ i).1, (hrec A₂ i).1, hD]
  · rw [(hrec A₁ i).2, (hrec A₂ i).2, hD]

/-- Explicit planar dual bijection `dualEquiv n : ArchDiagram n ≃ DualDiagram n`
(`\mathsc{dual}`). -/
noncomputable def dualEquiv (n : ℕ) : ArchDiagram n ≃ DualDiagram n :=
  Equiv.ofBijective dualOfArch
    ((Fintype.bijective_iff_injective_and_card dualOfArch).mpr
      ⟨dualOfArch_injective n, (card_dualDiagram_eq_card_archDiagram n).symm⟩)

/-- Forward evaluation of `dualEquiv n`. -/
@[simp, grind =] theorem dualEquiv_apply {n : ℕ} (A : ArchDiagram n) :
    dualEquiv n A = dualOfArch A := by rfl

/-! ### 2. Proof of Lemma 2.1 and Upper-Endpoint Companion -/

/-- Equivalence between `A.leftEnd i = A.leftEnd ⟨i + 1, hi⟩` and `A.Covers ⟨i + 1, hi⟩ i` in any
`A : ArchDiagram n`. -/
theorem ArchDiagram.leftEnd_eq_iff_covers_succ {n : ℕ} (A : ArchDiagram n)
    (i : Fin n) (hi : i.1 + 1 < n) :
    A.leftEnd i = A.leftEnd ⟨i.1 + 1, hi⟩ ↔ A.Covers ⟨i.1 + 1, hi⟩ i := by
  let i1 : Fin n := ⟨i.1 + 1, hi⟩
  have hilt : i < i1 := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
  constructor
  · intro hle_eq
    change A.leftEnd i = A.leftEnd i1 at hle_eq
    have hccw := A.ccwInc_otherEnd (Or.inl rfl) (Or.inl hle_eq) hilt
    rw [A.otherEnd_leftEnd, hle_eq, A.otherEnd_leftEnd, ← hle_eq] at hccw
    rw [ccwLt_iff_of_ne (A.lt i).ne' (hle_eq ▸ A.lt i1).ne'] at hccw
    have hr_lt : A.rightEnd i < A.rightEnd i1 := by
      rcases hccw with ⟨_, hbad⟩ | ⟨_, hr⟩
      · exact absurd hbad (not_lt_of_gt (hle_eq ▸ A.lt i1))
      · exact hr
    have hss : A.span i ⊂ A.span i1 :=
      (A.span_ssubset_iff i i1).mpr ⟨hle_eq.symm.le, hr_lt.le, hilt.ne⟩
    refine (A.covers_iff i1 i).mpr ⟨hss, fun ⟨l, hil, hli1⟩ ↦ ?_⟩
    obtain ⟨hl1, hr1, hne1⟩ := (A.span_ssubset_iff i l).mp hil
    obtain ⟨hl2, hr2, hne2⟩ := (A.span_ssubset_iff l i1).mp hli1
    have hvl : A.leftEnd l = A.leftEnd i := le_antisymm hl1 (hle_eq.symm ▸ hl2)
    have hrl1 : A.rightEnd i < A.rightEnd l := lt_of_le_of_ne hr1 fun hr_eq ↦
      hne1 (by_contra fun hne' ↦ A.edgeInj hne' (by rw [hvl, hr_eq]))
    have hrl2 : A.rightEnd l < A.rightEnd i1 := lt_of_le_of_ne hr2 fun hr_eq ↦
      hne2 (by_contra fun hne' ↦ A.edgeInj hne' (by rw [hvl, ← hle_eq, hr_eq]))
    have hil_lt : i < l := by
      by_contra hge
      have hccw' := A.ccwInc_otherEnd (Or.inl hvl.symm) (Or.inl rfl)
        (lt_of_le_of_ne (not_lt.mp hge) hne1.symm)
      rw [← hvl, A.otherEnd_leftEnd, hvl, A.otherEnd_leftEnd] at hccw'
      rw [ccwLt_iff_of_ne (hvl ▸ A.lt l).ne' (A.lt i).ne'] at hccw'
      rcases hccw' with ⟨_, hbad⟩ | ⟨_, hbad⟩
      exacts [not_lt_of_gt (A.lt i) hbad, not_lt_of_gt hrl1 hbad]
    have hli1_lt : l < i1 := by
      by_contra hge
      have hccw' := A.ccwInc_otherEnd (Or.inl hle_eq) (Or.inl hvl.symm)
        (lt_of_le_of_ne (not_lt.mp hge) hne2.symm)
      rw [hle_eq, A.otherEnd_leftEnd, ← hle_eq, ← hvl, A.otherEnd_leftEnd, hvl] at hccw'
      rw [ccwLt_iff_of_ne (hle_eq ▸ A.lt i1).ne' (hvl ▸ A.lt l).ne'] at hccw'
      rcases hccw' with ⟨_, hbad⟩ | ⟨_, hbad⟩
      exacts [not_lt_of_gt (hvl ▸ A.lt l) hbad, not_lt_of_gt hrl2 hbad]
    have := Fin.lt_def.mp hil_lt; have := Fin.lt_def.mp hli1_lt
    dsimp [i1] at *; omega
  · intro hc
    have hr_le : A.rightEnd i ≤ regionBelow A i1 :=
      (A.covers_lt_iff_rightEnd_le_regionBelow hc).1.mp hilt
    obtain ⟨hcov, hsub, hdisj⟩ := arch_left_children_partition A i1
    have hlt_ld : A.leftEnd i1 < regionBelow A i1 := lt_of_le_of_lt
      ((A.span_subset_iff i i1).mp hc.ssubset.subset).1 (lt_of_lt_of_le (A.lt i) hr_le)
    obtain ⟨k_L, hkL_Q, hkL_mem⟩ := hcov (A.leftEnd i1) le_rfl hlt_ld
    have hl_kL : A.leftEnd k_L = A.leftEnd i1 :=
      le_antisymm ((A.mem_span k_L _).mp hkL_mem).1 (hsub k_L hkL_Q).1
    have hkL_lt : k_L < i1 :=
      (A.covers_lt_iff_rightEnd_le_regionBelow hkL_Q.1).1.mpr hkL_Q.2
    by_cases hik : i = k_L
    · change A.leftEnd i = A.leftEnd i1
      rw [hik]; exact hl_kL
    · exfalso
      have hk_right : A.rightEnd k_L ≤ A.leftEnd i := by
        by_contra hgt; push Not at hgt
        have hzk : A.leftEnd i ∈ A.span k_L :=
          (A.mem_span k_L _).mpr ⟨hl_kL ▸ ((A.span_subset_iff i i1).mp hc.ssubset.subset).1, hgt⟩
        exact Set.disjoint_left.mp (hdisj k_L i hkL_Q ⟨hc, hr_le⟩ (Ne.symm hik)) hzk
          (A.leftEnd_mem_span i)
      have hi_lt_kL := arch_partition_label_gt A hcov hsub hdisj hkL_Q ⟨hc, hr_le⟩ hk_right
      have := Fin.lt_def.mp hi_lt_kL; have := Fin.lt_def.mp hkL_lt
      dsimp [i1] at *; omega

/-- Upper-endpoint companion to Lemma 2.1: `A.rightEnd i = A.rightEnd ⟨i + 1, hi⟩` iff
`A.Covers i ⟨i + 1, hi⟩`. -/
theorem ArchDiagram.rightEnd_eq_iff_covers_succ {n : ℕ} (A : ArchDiagram n)
    (i : Fin n) (hi : i.1 + 1 < n) :
    A.rightEnd i = A.rightEnd ⟨i.1 + 1, hi⟩ ↔ A.Covers i ⟨i.1 + 1, hi⟩ := by
  let i1 : Fin n := ⟨i.1 + 1, hi⟩
  have hilt : i < i1 := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
  constructor
  · intro hre_eq
    change A.rightEnd i = A.rightEnd i1 at hre_eq
    have hccw := A.ccwInc_otherEnd (Or.inr rfl) (Or.inr hre_eq) hilt
    rw [A.otherEnd_rightEnd, hre_eq, A.otherEnd_rightEnd, ← hre_eq] at hccw
    rw [ccwLt_iff_of_ne (A.lt i).ne (hre_eq ▸ A.lt i1).ne] at hccw
    have hl_lt : A.leftEnd i < A.leftEnd i1 := by
      rcases hccw with ⟨hbad, _⟩ | ⟨_, hl⟩
      · exact absurd hbad (not_lt_of_gt (A.lt i))
      · exact hl
    have hss : A.span i1 ⊂ A.span i :=
      (A.span_ssubset_iff i1 i).mpr ⟨hl_lt.le, hre_eq.symm.le, hilt.ne'⟩
    refine (A.covers_iff i i1).mpr ⟨hss, fun ⟨l, hi1l, hli⟩ ↦ ?_⟩
    obtain ⟨hl1, hr1, hne1⟩ := (A.span_ssubset_iff i1 l).mp hi1l
    obtain ⟨hl2, hr2, hne2⟩ := (A.span_ssubset_iff l i).mp hli
    have hvl : A.rightEnd l = A.rightEnd i := le_antisymm hr2 (hre_eq.symm ▸ hr1)
    have hll1 : A.leftEnd l < A.leftEnd i1 := lt_of_le_of_ne hl1 fun hl_eq ↦
      hne1 (by_contra fun hne' ↦ A.edgeInj hne' (by rw [hl_eq, hvl, hre_eq]))
    have hll2 : A.leftEnd i < A.leftEnd l := lt_of_le_of_ne hl2 fun hl_eq ↦
      hne2 (by_contra fun hne' ↦ A.edgeInj hne' (by rw [← hl_eq, hvl]))
    have hil_lt : i < l := by
      by_contra hge
      have hccw' := A.ccwInc_otherEnd (Or.inr hvl.symm) (Or.inr rfl)
        (lt_of_le_of_ne (not_lt.mp hge) hne2)
      rw [← hvl, A.otherEnd_rightEnd, hvl, A.otherEnd_rightEnd] at hccw'
      rw [ccwLt_iff_of_ne (hvl ▸ A.lt l).ne (A.lt i).ne] at hccw'
      rcases hccw' with ⟨hbad, _⟩ | ⟨_, hbad⟩
      exacts [not_lt_of_gt (hvl ▸ A.lt l) hbad, not_lt_of_gt hll2 hbad]
    have hli1_lt : l < i1 := by
      by_contra hge
      have hccw' := A.ccwInc_otherEnd (Or.inr hre_eq) (Or.inr hvl.symm)
        (lt_of_le_of_ne (not_lt.mp hge) hne1)
      rw [hre_eq, A.otherEnd_rightEnd, ← hre_eq, ← hvl, A.otherEnd_rightEnd, hvl] at hccw'
      rw [ccwLt_iff_of_ne (hre_eq ▸ A.lt i1).ne (hvl ▸ A.lt l).ne] at hccw'
      rcases hccw' with ⟨hbad, _⟩ | ⟨_, hbad⟩
      exacts [not_lt_of_gt (hre_eq ▸ A.lt i1) hbad, not_lt_of_gt hll1 hbad]
    have := Fin.lt_def.mp hil_lt; have := Fin.lt_def.mp hli1_lt
    dsimp [i1] at *; omega
  · intro hc
    let d := regionBelow A i
    have hri1_le : A.rightEnd i1 ≤ A.rightEnd i := ((A.span_subset_iff i1 i).mp hc.ssubset.subset).2
    have hl_gt : d < A.leftEnd i1 :=
      (A.covers_lt_iff_rightEnd_le_regionBelow hc).2.mp hilt
    have hd1_le : d.1 + 1 ≤ (A.rightEnd i).1 := by
      have := Fin.lt_def.mp hl_gt; have := Fin.lt_def.mp (lt_of_lt_of_le (A.lt i1) hri1_le); omega
    let d1 : Fin (n + 1) := ⟨d.1 + 1, lt_of_le_of_lt hd1_le (A.rightEnd i).2⟩
    obtain ⟨hcov, hsub, hdisj⟩ := arch_right_children_partition A i hd1_le
    let b1 : Fin (n + 1) := ⟨(A.rightEnd i).1 - 1, by have := (A.rightEnd i).2; omega⟩
    have hd1_b1 : d1 ≤ b1 := by
      rw [Fin.le_def]; dsimp [d1, b1]
      have := Fin.lt_def.mp hl_gt; have := Fin.lt_def.mp (lt_of_lt_of_le (A.lt i1) hri1_le); omega
    have hb1_lt : b1 < A.rightEnd i := Fin.lt_def.mpr (by
      dsimp [b1]; have := Fin.lt_def.mp (A.lt i); omega)
    obtain ⟨k_R, hkR_Q, hkR_mem⟩ := hcov b1 hd1_b1 hb1_lt
    have hr_kR : A.rightEnd k_R = A.rightEnd i := by
      apply le_antisymm (hsub k_R hkR_Q).2
      rw [Fin.le_def]; have := Fin.lt_def.mp ((A.mem_span k_R b1).mp hkR_mem).2
      dsimp [b1] at this; omega
    have hkR_gt : i < k_R :=
      (A.covers_lt_iff_rightEnd_le_regionBelow hkR_Q.1).2.mpr
        (Fin.lt_def.mpr (by
          have h2 : d1 ≤ A.leftEnd k_R := hkR_Q.2
          have := Fin.le_def.mp h2; dsimp [d1] at this; omega))
    by_cases hi1k : i1 = k_R
    · exact (hi1k ▸ hr_kR).symm
    · exfalso
      have hi1_Q : A.Covers i i1 ∧ d1 ≤ A.leftEnd i1 :=
        ⟨hc, Fin.le_def.mpr (by have := Fin.lt_def.mp hl_gt; dsimp [d1]; omega)⟩
      have hi1_left : A.rightEnd i1 ≤ A.leftEnd k_R := by
        by_contra hgt; push Not at hgt
        let z := max (A.leftEnd i1) (A.leftEnd k_R)
        have hzi : z ∈ A.span i1 := (A.mem_span i1 z).mpr ⟨le_max_left _ _, max_lt (A.lt i1) hgt⟩
        have hzk : z ∈ A.span k_R := (A.mem_span k_R z).mpr ⟨le_max_right _ _,
          max_lt (lt_of_lt_of_le (A.lt i1) (hri1_le.trans hr_kR.symm.le)) (A.lt k_R)⟩
        exact Set.disjoint_left.mp (hdisj i1 k_R hi1_Q hkR_Q hi1k) hzi hzk
      have hkR_lt_i1 := arch_partition_label_gt A hcov hsub hdisj hi1_Q hkR_Q hi1_left
      have := Fin.lt_def.mp hkR_gt; have := Fin.lt_def.mp hkR_lt_i1
      dsimp [i1] at *; omega

/-- **Lemma 2.1**: For `f ∈ minFactorizations n`, `A = archOfFact f`,
`D = dualOfArch A`, `F = cayleyEquiv n (dualToTree D)`, and any `i` with `i + 1 < n`, the four
conditions `(1) a_i = a_{i+1}`, `(2) A.Covers (i + 1) i`, `(3) d(\overline{i+1}) ∈ \bar{i}`, and
`(4) F.IsChild (i + 1) i` are equivalent. -/
theorem lemma_helpful_tfae {n : ℕ} (f : {f // f ∈ minFactorizations n})
    (i : Fin n) (hi : i.1 + 1 < n) :
    let A := archOfFact f
    let D := dualOfArch A
    let F := cayleyEquiv n (dualToTree D)
    let i1 : Fin n := ⟨i.1 + 1, hi⟩
    List.TFAE
      [leftEnd (f.1 i) = leftEnd (f.1 i1),
       A.Covers i1 i,
       dualChildEnd D i1 ∈ (D.edgeEquiv i : Sym2 (Fin (n + 1))),
       F.2.IsChild i1 i] := by
  intro A D F i1
  have h12 : leftEnd (f.1 i) = leftEnd (f.1 i1) ↔ A.Covers i1 i := by
    rw [← archOfFact_leftEnd f i, ← archOfFact_leftEnd f i1]
    exact A.leftEnd_eq_iff_covers_succ i hi
  have h24 : A.Covers i1 i ↔ F.2.IsChild i1 i := by
    have hFD : F = hasseForest A := cayleyEquiv_dualToTree_dualOfArch A
    rw [hFD, hasseForest_isChild_iff]
  have h34 : dualChildEnd D i1 ∈ (D.edgeEquiv i : Sym2 (Fin (n + 1))) ↔ F.2.IsChild i1 i := by
    have hDT : F = cayleyEquiv n
        (ofConcreteRootedEdgeTree D.graph D.isTree_graph (Fin.last n) D.edgeEquiv) := by
      change cayleyEquiv n (dualToTree D) = _
      rw [dualToTree_def]
    rw [hDT, cayley_isChild_ofConcreteRootedEdgeTree, ← dualChildEnd_def,
      ← dualChildEnd_def, SimpleGraph.IsRootedForest.isChild_iff]
    have hedge := cayleyPush_forestParent_mem_edge D.graph D.isTree_graph (Fin.last n)
      D.edgeEquiv i
    rw [← dualChildEnd_def] at hedge
    rw [hedge, Sym2.mem_iff]
    have hne : dualChildEnd D i1 ≠ dualChildEnd D i :=
      (dualChildEnd_injective D).ne (Fin.ne_of_val_ne (by dsimp [i1]; omega))
    have hnot_root : dualChildEnd D i ∉ ({Fin.last n} : Set (Fin (n + 1))) :=
      Set.mem_singleton_iff.not.mpr (dualChildEnd_lt_last D i).ne
    exact ⟨fun h ↦ ⟨hnot_root, (h.resolve_left hne).symm⟩, fun ⟨_, h⟩ ↦ Or.inr h.symm⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 4 := h24
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Upper-endpoint companion to Lemma 2.1 on `minFactorizations n`: `b_i = b_{i+1}` iff `i` covers
`i + 1` in `archOfFact f` iff `i + 1` is a child of `i` in `cayleyEquiv n (dualToTree ...)`. -/
theorem rightEnd_eq_iff_covers {n : ℕ} (f : {f // f ∈ minFactorizations n})
    (i : Fin n) (hi : i.1 + 1 < n) :
    let A := archOfFact f
    let F := cayleyEquiv n (dualToTree (dualOfArch A))
    let i1 : Fin n := ⟨i.1 + 1, hi⟩
    (rightEnd (f.1 i) = rightEnd (f.1 i1) ↔ A.Covers i i1) ∧
      (A.Covers i i1 ↔ F.2.IsChild i i1) := by
  intro A F i1
  refine ⟨?_, ?_⟩
  · rw [← archOfFact_rightEnd f i, ← archOfFact_rightEnd f i1]
    exact A.rightEnd_eq_iff_covers_succ i hi
  · have hFD : F = hasseForest A := cayleyEquiv_dualToTree_dualOfArch A
    rw [hFD, hasseForest_isChild_iff]

/-! ### 3. Base-Case Bijection `\mathsc{cda}` (Theorem 2.4) and Theorem 1.1 -/

/-- Base-case composite bijection `\mathsc{cda} = \mathsc{cay} \circ \mathsc{dual} \circ
\mathsc{arch} : \mathcal{F}_n ≃ \mathcal{R}_n`. -/
noncomputable def cdaEquiv (n : ℕ) :
    {f // f ∈ minFactorizations n} ≃ RootedForestN n :=
  (archFactEquiv n).symm.trans ((dualEquiv n).trans ((dualToTreeEquiv n).trans (cayleyEquiv n)))

/-- Function wrapper `\mathsc{cda}(f)` for `cdaEquiv n f`. -/
noncomputable def cda {n : ℕ} (f : {f // f ∈ minFactorizations n}) : RootedForestN n :=
  cdaEquiv n f

/-- Definitional unfolding of `cda`. -/
theorem cda_def {n : ℕ} (f : {f // f ∈ minFactorizations n}) : cda f = cdaEquiv n f := by rfl

/-- `cdaEquiv n f` equals `hasseForest (archOfFact f)`. -/
@[simp, grind =] theorem cdaEquiv_apply {n : ℕ} (f : {f // f ∈ minFactorizations n}) :
    cdaEquiv n f = hasseForest (archOfFact f) := by
  change cayleyEquiv n (dualToTreeEquiv n (dualEquiv n ((archFactEquiv n).symm f))) = _
  rw [archFactEquiv_symm_apply, dualEquiv_apply, dualToTreeEquiv_apply,
    cayleyEquiv_dualToTree_dualOfArch]

private lemma sum_fin_val_eq_choose_two (n : ℕ) : ∑ i : Fin n, i.1 = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    simp only [Fin.val_castSucc, Fin.val_last, ih, add_comm]

private lemma sum_dualChildEnd_int {n : ℕ} (D : DualDiagram n) :
    ∑ i : Fin n, ((dualChildEnd D i).1 : ℤ) = (Nat.choose n 2 : ℤ) := by
  classical
  let g : Fin n → Fin n := fun i ↦
    ⟨(dualChildEnd D i).1, Fin.lt_def.mp (dualChildEnd_lt_last D i)⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
    dualChildEnd_injective D (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hval : ∀ i : Fin n, ((dualChildEnd D i).1 : ℤ) = ((e i).1 : ℤ) := fun _ ↦ rfl
  simp_rw [hval]
  rw [Equiv.sum_comp e (fun k : Fin n ↦ (k.1 : ℤ)), ← Nat.cast_sum, sum_fin_val_eq_choose_two]

/-- **Theorem 2.4** (`\label{thm:kone}`, sign typo repaired): `\mathsc{cda} : \mathcal{F}_n ≃
\mathcal{R}_n` is a bijection satisfying `area(f) = maj(\mathsc{cda}(f))`,
`coarea(f) = comaj(\mathsc{cda}(f))`, and `h(i) = b_i - a_i` for every `i : Fin n`. -/
theorem thm_kone {n : ℕ} (f : {f // f ∈ minFactorizations n}) :
    let F := cdaEquiv n f
    area f.1 = (F.2.maj : ℤ) ∧
      coarea f.1 = (F.2.comaj : ℤ) ∧
      (∀ i : Fin n, F.2.hookLength i = (rightEnd (f.1 i)).1 - (leftEnd (f.1 i)).1) ∧
      (∀ i : Fin n, (F.2.hookLength i : ℤ) =
        ((rightEnd (f.1 i)).1 : ℤ) - ((leftEnd (f.1 i)).1 : ℤ)) := by
  intro F
  let A := archOfFact f
  let D := dualOfArch A
  have hF_eq : F = cayleyEquiv n (dualToTree D) := by
    dsimp [F, D, A]; rw [cdaEquiv_apply, cayleyEquiv_dualToTree_dualOfArch]
  have hhook : ∀ i : Fin n, F.2.hookLength i = (rightEnd (f.1 i)).1 - (leftEnd (f.1 i)).1 := by
    intro i
    rw [hF_eq, key_lemma_hookLength A i, archOfFact_leftEnd, archOfFact_rightEnd]
  have hhook_int : ∀ i : Fin n,
      (F.2.hookLength i : ℤ) = ((rightEnd (f.1 i)).1 : ℤ) - ((leftEnd (f.1 i)).1 : ℤ) := by
    intro i
    have hlt := ((isMinFactorization_iff.mp (mem_minFactorizations.mp f.2)).1 i).leftEnd_lt_rightEnd
    rw [hhook i, Nat.cast_sub (Fin.lt_def.mp hlt).le]
  have hmaj : area f.1 = (F.2.maj : ℤ) := by
    rw [hF_eq, SimpleGraph.IsRootedForest.maj_def, Nat.cast_sum, area_def]
    have hterm : ∀ i : Fin n,
        (((cayleyEquiv n (dualToTree D)).2.leftHookLength i : ℕ) : ℤ) =
          ((dualChildEnd D i).1 : ℤ) - ((leftEnd (f.1 i)).1 : ℤ) := by
      intro i
      rw [key_lemma_leftHookLength A i, dualChildEnd_dualOfArch, archOfFact_leftEnd]
      have hd_le := ((A.mem_span i _).mp (regionBelow_mem_and_uncovered A i).1).1
      rw [archOfFact_leftEnd] at hd_le
      exact Nat.cast_sub (Fin.le_def.mp hd_le)
    simp_rw [hterm]
    conv_rhs => rw [Finset.sum_sub_distrib, sum_dualChildEnd_int D]
  have hcomaj : coarea f.1 = (F.2.comaj : ℤ) := by
    rw [hF_eq, SimpleGraph.IsRootedForest.comaj_def, Nat.cast_sum, coarea_def]
    have hterm : ∀ i : Fin n,
        (((cayleyEquiv n (dualToTree D)).2.rightHookLength i : ℕ) : ℤ) =
          (((rightEnd (f.1 i)).1 : ℤ) - 1) - ((dualChildEnd D i).1 : ℤ) := by
      intro i
      rw [key_lemma_rightHookLength A i, dualChildEnd_dualOfArch, archOfFact_rightEnd]
      have hd_lt := Fin.lt_def.mp ((A.mem_span i _).mp (regionBelow_mem_and_uncovered A i).1).2
      rw [archOfFact_rightEnd] at hd_lt
      omega
    simp_rw [hterm]
    conv_rhs => rw [Finset.sum_sub_distrib, sum_dualChildEnd_int D]
  exact ⟨hmaj, hcomaj, hhook, hhook_int⟩

/-- Non-vacuity witness: `minFactorizations 2` is nonempty. -/
theorem minFactorizations_two_nonempty : (minFactorizations 2).Nonempty := by
  obtain ⟨f, hf⟩ := minKFactorizations_nonempty 1 2 le_rfl
  exact ⟨(minKFactorizationsOneEquiv 2 ⟨f, hf⟩).1, (minKFactorizationsOneEquiv 2 ⟨f, hf⟩).2⟩

/-- Refutation of the literal sign `h(i) = a_i - b_i` printed in Theorem 2.4 (`kparking.tex:914`):
since `a_i < b_i` and `1 ≤ h(i)`, the equality `(h(i) : ℤ) = a_i - b_i` fails at every index `i` of
every minimal factorization in `minFactorizations 2` (and for all `n ≥ 1`). -/
theorem thm_kone_literal_sign_false :
    (∀ {n : ℕ} (f : {f // f ∈ minFactorizations n}) (i : Fin n),
      ((cdaEquiv n f).2.hookLength i : ℤ) ≠
        ((leftEnd (f.1 i)).1 : ℤ) - ((rightEnd (f.1 i)).1 : ℤ)) ∧
      ¬ ∀ (f : {f // f ∈ minFactorizations 2}) (i : Fin 2),
        ((cdaEquiv 2 f).2.hookLength i : ℤ) =
          ((leftEnd (f.1 i)).1 : ℤ) - ((rightEnd (f.1 i)).1 : ℤ) := by
  have hall : ∀ {n : ℕ} (f : {f // f ∈ minFactorizations n}) (i : Fin n),
      ((cdaEquiv n f).2.hookLength i : ℤ) ≠
        ((leftEnd (f.1 i)).1 : ℤ) - ((rightEnd (f.1 i)).1 : ℤ) := by
    intro n f i
    have hpos : 1 ≤ (cdaEquiv n f).2.hookLength i := (cdaEquiv n f).2.one_le_hookLength i
    have hlt := Fin.lt_def.mp
      (((isMinFactorization_iff.mp (mem_minFactorizations.mp f.2)).1 i).leftEnd_lt_rightEnd)
    omega
  refine ⟨hall, fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := minFactorizations_two_nonempty
  exact hall ⟨f, hf⟩ 0 (h ⟨f, hf⟩ 0)

/-- Composite bijection `oldIrvRatEquiv n : \mathcal{F}_n ≃ \mathcal{R}_n` (`\mathsc{gp} \circ
\mathsc{cda}`) sending `(area, coarea)` to `(inv, coinv)` for all `n : ℕ`. -/
noncomputable def oldIrvRatEquiv (n : ℕ) :
    {f // f ∈ minFactorizations n} ≃ RootedForestN n :=
  (cdaEquiv n).trans (SimpleGraph.rootedForestMajInvEquiv (Fin n))

/-- Pointwise `(area, coarea) = (inv, coinv)` identity for `oldIrvRatEquiv n`. -/
theorem oldIrvRatEquiv_area_coarea {n : ℕ} (f : {f // f ∈ minFactorizations n}) :
    area f.1 = ((oldIrvRatEquiv n f).2.inv : ℤ) ∧
      coarea f.1 = ((oldIrvRatEquiv n f).2.coinv : ℤ) := by
  obtain ⟨ha, hc, _, _⟩ := thm_kone f
  exact ⟨ha.trans (congrArg Nat.cast
      (SimpleGraph.inv_rootedForestMajInvEquiv (cdaEquiv n f)).symm),
    hc.trans (congrArg Nat.cast
      (SimpleGraph.coinv_rootedForestMajInvEquiv (cdaEquiv n f)).symm)⟩

/-- **Theorem 1.1** (`\label{thm:oldirvrat}`, Irving–Rattan 2021): For every `n : ℕ`, the joint
distribution of `(inv, coinv)` over `\mathcal{R}_n` equals that of `(area, coarea)` over
`\mathcal{F}_n`. -/
theorem thm_oldirvrat (n : ℕ) (p : ℤ × ℤ) :
    ((minFactorizations n).filter (fun f ↦ (area f, coarea f) = p)).card =
      (Finset.univ.filter (fun F : RootedForestN n ↦
        ((F.2.inv : ℤ), (F.2.coinv : ℤ)) = p)).card := by
  classical
  have hsub : ((minFactorizations n).filter (fun f ↦ (area f, coarea f) = p)).card =
      (Finset.univ.filter (fun f : {f // f ∈ minFactorizations n} ↦
        (area f.1, coarea f.1) = p)).card := by
    refine Finset.card_bij
      (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).1⟩)
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨f, hf⟩ hmem ↦ ⟨f, Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp hmem).2⟩, rfl⟩)
  rw [hsub]
  refine Finset.card_equiv (oldIrvRatEquiv n) fun f ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨ha, hc⟩ := oldIrvRatEquiv_area_coarea f
  rw [ha, hc]

/-- Bivariate generating-sum form of Theorem 1.1. -/
theorem sum_minFactorizations_area_coarea {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℤ → ℤ → M) :
    ∑ f ∈ minFactorizations n, g (area f) (coarea f) =
      ∑ F : RootedForestN n, g (F.2.inv : ℤ) (F.2.coinv : ℤ) := by
  classical
  rw [← Finset.sum_coe_sort (minFactorizations n)]
  refine Fintype.sum_equiv (oldIrvRatEquiv n) _ _ fun f ↦ ?_
  obtain ⟨ha, hc⟩ := oldIrvRatEquiv_area_coarea f
  rw [ha, hc]

end Papers.arxiv_2110_13906
