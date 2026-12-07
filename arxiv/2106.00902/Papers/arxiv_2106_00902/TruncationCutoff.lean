module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.SublinearSpace

/-!
# Smooth-Ramp Truncation Cutoff `ψₙ` (`Proposition 4.5`)

This module formalizes the smooth-ramp truncation cutoff $\psi_n \in C_{b,\mathrm{Lip}}(\mathbb{R})$
defined in Section 4 (`Proposition 4.5`, eq. `(4.2)`) of Li and Zong (`arXiv:2106.00902`),
establishing its bounded Lipschitz regularity, its variational sup-convolution identity, and its
two-sided indicator sandwich $n \mathbf{1}_{\{|x| \geq n\}} \leq \psi_n(x) \leq
n \mathbf{1}_{\{|x| \geq n - 1\}}$.

## Main declarations

* `Papers.arxiv_2106_00902.psiCutoff`, `Papers.arxiv_2106_00902.psiCutoff_def`,
  `Papers.arxiv_2106_00902.psiCutoff_apply`: smooth-ramp truncation cutoff $\psi_n$.
* `Papers.arxiv_2106_00902.psiCutoff_isBoundedLip`: $\psi_n \in C_{b,\mathrm{Lip}}(\mathbb{R})$.
* `Papers.arxiv_2106_00902.psiCutoff_eq_sSup`: variational sup-convolution formula `(4.2)`.
* `Papers.arxiv_2106_00902.indicator_le_psiCutoff_le_indicator`: indicator sandwich
  (`Proposition 4.5`).

## Source correspondence

* Section 4, `Proposition 4.5` (equation `(4.2)`, `main.tex` lines 340–347):
  `psiCutoff`, `psiCutoff_eq_sSup`, `psiCutoff_isBoundedLip`,
  `indicator_le_psiCutoff_le_indicator`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2106_00902

/-! ### 4. Smooth-ramp truncation cutoff `ψₙ` (`Proposition 4.5`) -/

section TruncationCutoff

/-- Smooth-ramp truncation cutoff `ψₙ(x) = max 0 (min n (n * (|x| - (n - 1))))` (`(4.2)`). -/
def psiCutoff (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min (n : ℝ) ((n : ℝ) * (|x| - ((n : ℝ) - 1))))

/-- Function-level unfolding of `psiCutoff n`. -/
theorem psiCutoff_def (n : ℕ) :
    psiCutoff n = fun x ↦ max 0 (min (n : ℝ) ((n : ℝ) * (|x| - ((n : ℝ) - 1)))) := by
  rfl

/-- Pointwise evaluation of `psiCutoff n x`. -/
@[simp, grind =] theorem psiCutoff_apply (n : ℕ) (x : ℝ) :
    psiCutoff n x = max 0 (min (n : ℝ) ((n : ℝ) * (|x| - ((n : ℝ) - 1)))) := by
  rfl

/-- `psiCutoff n` is bounded and Lipschitz for every `n : ℕ`. -/
theorem psiCutoff_isBoundedLip (n : ℕ) : IsBoundedLip (psiCutoff n) := by
  let K : NNReal := ⟨(n : ℝ), Nat.cast_nonneg n⟩
  have hinner : LipschitzWith K (fun x : ℝ ↦ (n : ℝ) * (|x| - ((n : ℝ) - 1))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hsub : (|x| - ((n : ℝ) - 1)) - (|y| - ((n : ℝ) - 1)) = |x| - |y| := by ring
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y) (Nat.cast_nonneg n)
  rw [isBoundedLip_iff]
  refine ⟨⟨(n : ℝ), fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩, ⟨K, ?_⟩⟩
  · rw [psiCutoff_apply]
    have h0 : (0 : ℝ) ≤ max 0 (min (n : ℝ) ((n : ℝ) * (|x| - ((n : ℝ) - 1)))) := le_max_left 0 _
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [psiCutoff_apply]
    exact max_le (Nat.cast_nonneg n) (min_le_left _ _)
  · have hcomp := (LipschitzWith.id.const_max (0 : ℝ)).comp
      ((LipschitzWith.id.const_min (n : ℝ)).comp hinner)
    convert hcomp using 1
    · simp
    · ext; rfl

/-- Variational sup-convolution identity (`(4.2)`): for `n ≥ 1`,
`ψₙ(x) = sup_{y ∈ ℝ} { n 𝟏_{|y| ≥ n} - n |y - x| }`. -/
theorem psiCutoff_eq_sSup {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    psiCutoff n x =
      sSup {(n : ℝ) * Set.indicator {z : ℝ | (n : ℝ) ≤ |z|} 1 y - (n : ℝ) * |y - x| | y : ℝ} := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne :
      {(n : ℝ) * Set.indicator {z : ℝ | (n : ℝ) ≤ |z|} 1 y -
        (n : ℝ) * |y - x| | y : ℝ}.Nonempty :=
    ⟨(n : ℝ) * Set.indicator {z : ℝ | (n : ℝ) ≤ |z|} 1 x - (n : ℝ) * |x - x|, x, rfl⟩
  have hbdd :
      BddAbove {(n : ℝ) * Set.indicator {z : ℝ | (n : ℝ) ≤ |z|} 1 y -
        (n : ℝ) * |y - x| | y : ℝ} := by
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy : (n : ℝ) ≤ |y|
    · have hy_mem : y ∈ {z : ℝ | (n : ℝ) ≤ |z|} := hy
      simp only [Set.indicator_of_mem hy_mem, Pi.one_apply, mul_one]
      linarith [mul_nonneg hn0 (abs_nonneg (y - x))]
    · have hy_nmem : y ∉ {z : ℝ | (n : ℝ) ≤ |z|} := hy
      simp only [Set.indicator_of_notMem hy_nmem, mul_zero, zero_sub]
      linarith [mul_nonneg hn0 (abs_nonneg (y - x))]
  apply le_antisymm
  · rcases lt_trichotomy |x| ((n : ℝ) - 1) with hlt | heq | hgt
    · have hnonpos : (n : ℝ) * (|x| - ((n : ℝ) - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn0 (by linarith)
      have hpsi : psiCutoff n x = 0 := by
        rw [psiCutoff_apply, min_eq_right (hnonpos.trans hn0), max_eq_left hnonpos]
      rw [hpsi]
      refine le_csSup_of_le hbdd ⟨x, rfl⟩ ?_
      have hx_not : x ∉ {z : ℝ | (n : ℝ) ≤ |z|} := by simp; linarith
      simp [hx_not]
    · have hpsi : psiCutoff n x = 0 := by
        rw [psiCutoff_apply, heq, sub_self, mul_zero, min_eq_right hn0, max_self]
      rw [hpsi]
      refine le_csSup_of_le hbdd ⟨x, rfl⟩ ?_
      have hx_not : x ∉ {z : ℝ | (n : ℝ) ≤ |z|} := by simp; linarith
      simp [hx_not]
    · rcases le_or_gt (n : ℝ) |x| with hge | hlt_n
      · have hge_n : (n : ℝ) ≤ (n : ℝ) * (|x| - ((n : ℝ) - 1)) := by
          simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ |x| - ((n : ℝ) - 1) by linarith) hn0
        have hpsi : psiCutoff n x = (n : ℝ) := by
          rw [psiCutoff_apply, min_eq_left hge_n, max_eq_right hn0]
        rw [hpsi]
        refine le_csSup_of_le hbdd ⟨x, rfl⟩ ?_
        have hx_mem : x ∈ {z : ℝ | (n : ℝ) ≤ |z|} := hge
        simp [hx_mem]
      · have hle_n : (n : ℝ) * (|x| - ((n : ℝ) - 1)) ≤ (n : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left (show |x| - ((n : ℝ) - 1) ≤ 1 by linarith) hn0
        have hnonneg : 0 ≤ (n : ℝ) * (|x| - ((n : ℝ) - 1)) :=
          mul_nonneg hn0 (by linarith)
        have hpsi : psiCutoff n x = (n : ℝ) * (|x| - ((n : ℝ) - 1)) := by
          rw [psiCutoff_apply, min_eq_right hle_n, max_eq_right hnonneg]
        rw [hpsi]
        rcases le_total 0 x with hx0 | hx0
        · refine le_csSup_of_le hbdd ⟨(n : ℝ), rfl⟩ ?_
          have hmem : (n : ℝ) ∈ {z : ℝ | (n : ℝ) ≤ |z|} := by simp [abs_of_nonneg hn0]
          have habs_x : |x| = x := abs_of_nonneg hx0
          have hdiff : |(n : ℝ) - x| = (n : ℝ) - x := abs_of_nonneg (by linarith)
          simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hdiff, habs_x]
          ring_nf; exact le_rfl
        · refine le_csSup_of_le hbdd ⟨-(n : ℝ), rfl⟩ ?_
          have hmem : -(n : ℝ) ∈ {z : ℝ | (n : ℝ) ≤ |z|} := by simp [abs_neg, abs_of_nonneg hn0]
          have habs_x : |x| = -x := abs_of_nonpos hx0
          have hdiff : |-(n : ℝ) - x| = (n : ℝ) + x := by
            rw [show -(n : ℝ) - x = -((n : ℝ) + x) by ring, abs_neg, abs_of_nonneg (by linarith)]
          simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hdiff, habs_x]
          ring_nf; exact le_rfl
  · refine csSup_le hne ?_
    rw [psiCutoff_apply]
    rintro _ ⟨y, rfl⟩
    by_cases hy : (n : ℝ) ≤ |y|
    · have hy_mem : y ∈ {z : ℝ | (n : ℝ) ≤ |z|} := hy
      simp only [Set.indicator_of_mem hy_mem, Pi.one_apply, mul_one]
      have htri : (n : ℝ) - |x| ≤ |y - x| := by
        have h := abs_sub_abs_le_abs_sub y x
        linarith
      have h1 : (n : ℝ) - (n : ℝ) * |y - x| ≤ (n : ℝ) * (|x| - ((n : ℝ) - 1)) := by
        have hmul : (n : ℝ) * ((n : ℝ) - |x|) ≤ (n : ℝ) * |y - x| :=
          mul_le_mul_of_nonneg_left htri hn0
        linarith
      have h2 : (n : ℝ) - (n : ℝ) * |y - x| ≤ (n : ℝ) := by
        linarith [mul_nonneg hn0 (abs_nonneg (y - x))]
      exact (le_min h2 h1).trans (le_max_right 0 _)
    · have hy_nmem : y ∉ {z : ℝ | (n : ℝ) ≤ |z|} := hy
      simp only [Set.indicator_of_notMem hy_nmem, mul_zero, zero_sub]
      have hnonpos : -((n : ℝ) * |y - x|) ≤ 0 := by
        linarith [mul_nonneg hn0 (abs_nonneg (y - x))]
      exact hnonpos.trans (le_max_left 0 _)

/-- **Proposition 4.5**: for every `n ≥ 1` and `x : ℝ`,
`n 𝟏_{|x| ≥ n} ≤ ψₙ(x) ≤ n 𝟏_{|x| ≥ n - 1}`. -/
theorem indicator_le_psiCutoff_le_indicator {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * Set.indicator {z : ℝ | (n : ℝ) ≤ |z|} 1 x ≤ psiCutoff n x ∧
      psiCutoff n x ≤ (n : ℝ) * Set.indicator {z : ℝ | (n : ℝ) - 1 ≤ |z|} 1 x := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · by_cases hx : (n : ℝ) ≤ |x|
    · have hx_mem : x ∈ {z : ℝ | (n : ℝ) ≤ |z|} := hx
      have hge_n : (n : ℝ) ≤ (n : ℝ) * (|x| - ((n : ℝ) - 1)) := by
        simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ |x| - ((n : ℝ) - 1) by linarith) hn0
      simp only [Set.indicator_of_mem hx_mem, Pi.one_apply, mul_one, psiCutoff_apply]
      rw [min_eq_left hge_n, max_eq_right hn0]
    · have hx_nmem : x ∉ {z : ℝ | (n : ℝ) ≤ |z|} := hx
      simp only [Set.indicator_of_notMem hx_nmem, mul_zero, psiCutoff_apply]
      exact le_max_left 0 _
  · by_cases hx : (n : ℝ) - 1 ≤ |x|
    · have hx_mem : x ∈ {z : ℝ | (n : ℝ) - 1 ≤ |z|} := hx
      simp only [Set.indicator_of_mem hx_mem, Pi.one_apply, mul_one, psiCutoff_apply]
      exact max_le hn0 (min_le_left _ _)
    · have hx_nmem : x ∉ {z : ℝ | (n : ℝ) - 1 ≤ |z|} := hx
      simp only [Set.indicator_of_notMem hx_nmem, mul_zero, psiCutoff_apply]
      push Not at hx
      have hneg : (n : ℝ) * (|x| - ((n : ℝ) - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn0 (by linarith)
      exact max_le le_rfl ((min_le_right _ _).trans hneg)

end TruncationCutoff

end Papers.arxiv_2106_00902

end
