module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Clark, Alex Gonye, Steven J Miller,
   "Lessons from the German Tank Problem", arXiv:2101.08162 (v2),
   https://arxiv.org/abs/2101.08162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import «Papers».arxiv_2101_08162.Combinatorics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# German Tank Problem with Known Minimum

This module formalizes Section 2 (``) of Clark, Gonye, and Miller,
*Lessons from the German Tank Problem* (`arXiv:2101.08162v2`), deriving the probability mass
function of the sample maximum $M$, its expectation $\mathbb{E}[M] = \frac{k(N + 1)}{k + 1}$,
the unbiased estimator $\widehat{N} = m(1 + 1/k) - 1$, and its extreme-case properties.

## Main declarations

- `Papers.arxiv_2101_08162.sampleMax`: Maximum serial number of a nonempty sample.
- `Papers.arxiv_2101_08162.knownMinMaxCount_eq_sub` and `knownMinMaxCount_eq_choose`: Both
  counting proofs of the number of $k$-samples from $\{1, \dots, N\}$ with maximum $m$.
- `Papers.arxiv_2101_08162.knownMinMaxPMF_eq_choose_div`: The exact probability mass function
  $\Pr(M = m) = \binom{m - 1}{k - 1} / \binom{N}{k}$ for $1 \le k \le m \le N$.
- `Papers.arxiv_2101_08162.knownMinExpectedMax_eq`: Closed-form expected maximum
  $\mathbb{E}[M] = \frac{k(N + 1)}{k + 1}$.
- `Papers.arxiv_2101_08162.knownMinEstimate`: The estimator $\widehat{N}(m, k) = m(1 + 1/k) - 1$,
  its unbiasedness `knownMinEstimate_unbiased`, lower bound `le_knownMinEstimate`, and extreme
  cases (`k = 1`, `k = 2`, `k = N`).

## Source correspondence

- `GTPv10.tex`: Section 2 (``, lines
  352–399), Subsections 2.1 and 2.2, and Remarks at lines 380, 396, and 398.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_08162

open Finset MeasureTheory

/-! ### Sample maximum and support bounds -/

/-- The maximum observed serial number of a nonempty finite sample $A \subseteq \mathbb{N}$. -/
@[expose] def sampleMax (A : Finset ℕ) (hA : A.Nonempty) : ℕ :=
  A.max' hA

lemma sampleMax_def (A : Finset ℕ) (hA : A.Nonempty) :
    sampleMax A hA = A.max' hA := rfl

@[simp]
lemma sampleMax_le_iff {A : Finset ℕ} (hA : A.Nonempty) {m : ℕ} :
    sampleMax A hA ≤ m ↔ ∀ x ∈ A, x ≤ m :=
  Finset.max'_le_iff A hA

lemma sampleMax_mem {A : Finset ℕ} (hA : A.Nonempty) :
    sampleMax A hA ∈ A :=
  Finset.max'_mem A hA

/-- Any $k$-element subset $A \subseteq \{1, \dots, N\}$ with $1 \le k$ satisfies
$k \le \max A \le N$. -/
theorem sampleMax_mem_Icc {N k : ℕ} (hk : 1 ≤ k) {A : Finset ℕ}
    (hA : A ∈ knownMinSampleSpace N k) :
    ∃ hne : A.Nonempty, sampleMax A hne ∈ Finset.Icc k N := by
  rw [mem_knownMinSampleSpace] at hA
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hne, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have hsub : A ⊆ Finset.Icc 1 (sampleMax A hne) := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (hA.1 hx)).1, (sampleMax_le_iff hne).mp le_rfl x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [hA.2, Nat.card_Icc] at hcard
    omega
  · exact (Finset.mem_Icc.mp (hA.1 (sampleMax_mem hne))).2

/-- Complete census ($k = N$, Section 2): when $1 \le N$, the sole $N$-element subset of
$\{1, \dots, N\}$ necessarily has maximum equal to $N$. -/
theorem sampleMax_eq_of_mem_knownMinSampleSpace_self {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hA : A ∈ knownMinSampleSpace N N) :
    ∃ hne : A.Nonempty, sampleMax A hne = N := by
  obtain ⟨hne, hmem⟩ := sampleMax_mem_Icc hN hA
  rw [Finset.mem_Icc] at hmem
  exact ⟨hne, by omega⟩

/-! ### Counting samples with given maximum (Subsection 2.1) -/

/-- Number of $k$-element subsets of $\{1, \dots, N\}$ whose maximum is $m$. -/
@[expose] def knownMinMaxCount (N k m : ℕ) : ℕ :=
  ((knownMinSampleSpace N k).filter (fun A ↦ ∃ hA : A.Nonempty, sampleMax A hA = m)).card

lemma knownMinMaxCount_def (N k m : ℕ) :
    knownMinMaxCount N k m =
      ((knownMinSampleSpace N k).filter
        (fun A ↦ ∃ hA : A.Nonempty, sampleMax A hA = m)).card := rfl

/-- Zero probability of observing a maximum smaller than $k$ (for $1 \le k$). -/
theorem knownMinMaxCount_eq_zero_of_lt {N k m : ℕ} (hk : 1 ≤ k) (hm : m < k) :
    knownMinMaxCount N k m = 0 := by
  rw [knownMinMaxCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hA
  rintro ⟨hne, rfl⟩
  obtain ⟨hne', hmem⟩ := sampleMax_mem_Icc hk hA
  have hlo := (Finset.mem_Icc.mp hmem).1
  omega

/-- Zero probability of observing a maximum larger than $N$. -/
theorem knownMinMaxCount_eq_zero_of_gt {N k m : ℕ} (hm : N < m) :
    knownMinMaxCount N k m = 0 := by
  rw [knownMinMaxCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hA
  rintro ⟨hne, rfl⟩
  rw [mem_knownMinSampleSpace] at hA
  have hhi := (Finset.mem_Icc.mp (hA.1 (sampleMax_mem hne))).2
  omega

/-- First proof from Subsection 2.1: the $k$-subsets of $\{1, \dots, N\}$ with maximum $m$
are precisely the $k$-subsets of $\{1, \dots, m\}$ that are not contained in $\{1, \dots, m-1\}$,
giving count $\binom{m}{k} - \binom{m - 1}{k}$. -/
theorem knownMinMaxCount_eq_sub {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmN : m ≤ N) :
    knownMinMaxCount N k m = Nat.choose m k - Nat.choose (m - 1) k := by
  have hset :
      (knownMinSampleSpace N k).filter (fun A ↦ ∃ hA : A.Nonempty, sampleMax A hA = m) =
        (Finset.Icc 1 m).powersetCard k \ (Finset.Icc 1 (m - 1)).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, mem_knownMinSampleSpace, Finset.mem_sdiff,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsubN, hcard⟩, hne, hmax⟩
      refine ⟨⟨fun x hx ↦ ?_, hcard⟩, fun hsubm1 ↦ ?_⟩
      · rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp (hsubN hx)).1,
          hmax ▸ (sampleMax_le_iff hne).mp le_rfl x hx⟩
      · have hmem : m ∈ A := hmax ▸ sampleMax_mem hne
        have hle := (Finset.mem_Icc.mp (hsubm1.1 hmem)).2
        omega
    · rintro ⟨⟨hsubm, hcard⟩, hnot⟩
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hsubN : A ⊆ Finset.Icc 1 N := fun x hx ↦
        Finset.Icc_subset_Icc_right hmN (hsubm hx)
      refine ⟨⟨hsubN, hcard⟩, hne, ?_⟩
      have hle : sampleMax A hne ≤ m :=
        (sampleMax_le_iff hne).mpr fun x hx ↦ (Finset.mem_Icc.mp (hsubm hx)).2
      have hge : m ≤ sampleMax A hne := by
        by_contra hlt
        apply hnot
        refine ⟨fun x hx ↦ ?_, hcard⟩
        have hx1 := (Finset.mem_Icc.mp (hsubm hx)).1
        have hxm := (sampleMax_le_iff hne).mp le_rfl x hx
        rw [Finset.mem_Icc]
        omega
      omega
  have hsub_pow :
      (Finset.Icc 1 (m - 1)).powersetCard k ⊆ (Finset.Icc 1 m).powersetCard k :=
    Finset.powersetCard_mono (Finset.Icc_subset_Icc_right (Nat.sub_le m 1))
  rw [knownMinMaxCount_def, hset, Finset.card_sdiff_of_subset hsub_pow,
    Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Icc, Nat.card_Icc]
  have hm1 : 1 ≤ m := by omega
  simp [Nat.add_sub_cancel m 1, Nat.sub_add_cancel hm1]

/-- Second proof from Subsection 2.1: choosing $m$ as the maximum and selecting the remaining
$k - 1$ elements from $\{1, \dots, m - 1\}$ yields a bijection with
`knownMinSampleSpace (m - 1) (k - 1)`, giving count $\binom{m - 1}{k - 1}$. -/
theorem knownMinMaxCount_eq_choose {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmN : m ≤ N) :
    knownMinMaxCount N k m = Nat.choose (m - 1) (k - 1) := by
  classical
  have hset :
      (knownMinSampleSpace N k).filter (fun A ↦ ∃ hA : A.Nonempty, sampleMax A hA = m) =
        ((Finset.Icc 1 (m - 1)).powersetCard (k - 1)).image (insert m) := by
    ext A
    simp only [Finset.mem_filter, mem_knownMinSampleSpace, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsubN, hcard⟩, hne, hmax⟩
      have hmA : m ∈ A := hmax ▸ sampleMax_mem hne
      refine ⟨A.erase m, ⟨fun x hx ↦ ?_, ?_⟩, Finset.insert_erase hmA⟩
      · rw [Finset.mem_erase] at hx
        rw [Finset.mem_Icc]
        have hx1 := (Finset.mem_Icc.mp (hsubN hx.2)).1
        have hxm : x ≤ m := hmax ▸ (sampleMax_le_iff hne).mp le_rfl x hx.2
        omega
      · rw [Finset.card_erase_of_mem hmA, hcard]
    · rintro ⟨B, ⟨hsubm1, hcardB⟩, rfl⟩
      have hm_not : m ∉ B := fun hmB ↦ by
        have := (Finset.mem_Icc.mp (hsubm1 hmB)).2
        omega
      have hsubN : insert m B ⊆ Finset.Icc 1 N := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxB
        · exact Finset.mem_Icc.mpr ⟨by omega, hmN⟩
        · exact Finset.Icc_subset_Icc_right (by omega) (hsubm1 hxB)
      refine ⟨⟨hsubN, ?_⟩, Finset.insert_nonempty m B, ?_⟩
      · rw [Finset.card_insert_of_notMem hm_not, hcardB]
        omega
      · apply le_antisymm
        · rw [sampleMax_le_iff]
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxB
          · exact le_rfl
          · have := (Finset.mem_Icc.mp (hsubm1 hxB)).2
            omega
        · exact (sampleMax_le_iff (Finset.insert_nonempty m B)).mp le_rfl m
            (Finset.mem_insert_self m B)
  rw [knownMinMaxCount_def, hset, Finset.card_image_of_injOn, Finset.card_powersetCard,
    Nat.card_Icc]
  · simp [Nat.sub_add_cancel (show 1 ≤ m by omega)]
  · intro B₁ hB₁ B₂ hB₂ hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
    have hm1 : m ∉ B₁ := fun h ↦ by
      have := (Finset.mem_Icc.mp (hB₁.1 h)).2
      omega
    have hm2 : m ∉ B₂ := fun h ↦ by
      have := (Finset.mem_Icc.mp (hB₂.1 h)).2
      omega
    calc
      B₁ = (insert m B₁).erase m := (Finset.erase_insert hm1).symm
      _ = (insert m B₂).erase m := by rw [hEq]
      _ = B₂ := Finset.erase_insert hm2

/-- Remark 380: equating the two counting formulas for $N = m$ recovers Pascal's identity
$\binom{m}{k} = \binom{m - 1}{k} + \binom{m - 1}{k - 1}$. -/
theorem pascal_identity_from_sample_max {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Nat.choose m k = Nat.choose (m - 1) k + Nat.choose (m - 1) (k - 1) := by
  have h1 := knownMinMaxCount_eq_sub hk hkm le_rfl
  have h2 := knownMinMaxCount_eq_choose hk hkm le_rfl
  have hle : Nat.choose (m - 1) k ≤ Nat.choose m k :=
    Nat.choose_le_choose k (Nat.sub_le m 1)
  omega

/-! ### Probability mass function of the sample maximum -/

/-- The probability mass function $\Pr(M = m)$ of the sample maximum $M$ when drawing $k$
distinct serial numbers uniformly from $\{1, \dots, N\}$. -/
@[expose] noncomputable def knownMinMaxPMF (N k m : ℕ) : ℝ :=
  (knownMinMaxCount N k m : ℝ) / (Nat.choose N k : ℝ)

lemma knownMinMaxPMF_def (N k m : ℕ) :
    knownMinMaxPMF N k m = (knownMinMaxCount N k m : ℝ) / (Nat.choose N k : ℝ) := rfl

/-- Connection between `knownMinMaxPMF` and the uniform measure `knownMinUniformMeasure N k`. -/
theorem knownMinMaxPMF_eq_uniformMeasure (N k m : ℕ) :
    knownMinMaxPMF N k m =
      (knownMinUniformMeasure N k
        {A | ∃ hA : A.Nonempty, sampleMax A hA = m}).toReal := by
  classical
  rw [knownMinMaxPMF_def, knownMinUniformMeasure_apply, knownMinMaxCount_def,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rfl

/-- Outside $k \le m \le N$, the probability mass function $\Pr(M = m)$ vanishes. -/
theorem knownMinMaxPMF_eq_zero_of_not_mem_Icc {N k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∉ Finset.Icc k N) :
    knownMinMaxPMF N k m = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hlt | hgt
  · simp [knownMinMaxPMF_def, knownMinMaxCount_eq_zero_of_lt hk hlt]
  · simp [knownMinMaxPMF_def, knownMinMaxCount_eq_zero_of_gt hgt]

/-- First closed form in Subsection 2.1:
$\Pr(M = m) = \frac{\binom{m}{k} - \binom{m - 1}{k}}{\binom{N}{k}}$ for $1 \le k \le m \le N$. -/
theorem knownMinMaxPMF_eq_sub_div {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmN : m ≤ N) :
    knownMinMaxPMF N k m =
      ((Nat.choose m k : ℝ) - (Nat.choose (m - 1) k : ℝ)) / (Nat.choose N k : ℝ) := by
  have hle : Nat.choose (m - 1) k ≤ Nat.choose m k :=
    Nat.choose_le_choose k (Nat.sub_le m 1)
  rw [knownMinMaxPMF_def, knownMinMaxCount_eq_sub hk hkm hmN, Nat.cast_sub hle]

/-- Second closed form in Subsection 2.1:
$\Pr(M = m) = \binom{m - 1}{k - 1} / \binom{N}{k}$ for $1 \le k \le m \le N$. -/
theorem knownMinMaxPMF_eq_choose_div {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmN : m ≤ N) :
    knownMinMaxPMF N k m =
      (Nat.choose (m - 1) (k - 1) : ℝ) / (Nat.choose N k : ℝ) := by
  rw [knownMinMaxPMF_def, knownMinMaxCount_eq_choose hk hkm hmN]

/-- Simplification from the CDF-difference formula to $\binom{m - 1}{k - 1} / \binom{N}{k}$ via
Pascal's identity (Subsection 2.1, first proof). -/
theorem knownMinMaxPMF_sub_div_eq_choose_div {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((Nat.choose m k : ℝ) - (Nat.choose (m - 1) k : ℝ)) / (Nat.choose N k : ℝ) =
      (Nat.choose (m - 1) (k - 1) : ℝ) / (Nat.choose N k : ℝ) := by
  have hp := pascal_identity (m - 1) hk
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hp
  have hpR : (Nat.choose m k : ℝ) =
      (Nat.choose (m - 1) k : ℝ) + (Nat.choose (m - 1) (k - 1) : ℝ) := by
    exact_mod_cast hp
  rw [hpR]
  ring

/-- The probabilities $\Pr(M = m)$ for $m \in \{k, \dots, N\}$ sum to $1$. -/
theorem sum_knownMinMaxPMF_eq_one {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (∑ m ∈ Finset.Icc k N, knownMinMaxPMF N k m) = 1 := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  calc
    (∑ m ∈ Finset.Icc k N, knownMinMaxPMF N k m) =
        ∑ m ∈ Finset.Icc k N,
          (Nat.choose (m - 1) (k - 1) : ℝ) / (Nat.choose N k : ℝ) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      exact knownMinMaxPMF_eq_choose_div hk hm.1 hm.2
    _ = ((∑ m ∈ Finset.Icc k N, Nat.choose (m - 1) (k - 1) : ℕ) : ℝ) /
          (Nat.choose N k : ℝ) := by
      rw [← Finset.sum_div, Nat.cast_sum]
    _ = ((∑ l ∈ Finset.Icc (k - 1) (N - 1), Nat.choose l (k - 1) : ℕ) : ℝ) /
          (Nat.choose N k : ℝ) := by
      congr 2
      symm
      refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_Icc] at hl ⊢
        omega
      · intro l₁ _ l₂ _ h
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l _
        simp
    _ = (Nat.choose N k : ℝ) / (Nat.choose N k : ℝ) := by
      rw [hockey_stick_identity_general (k - 1) (N - 1),
        Nat.sub_add_cancel (show 1 ≤ N by omega), Nat.sub_add_cancel hk]
    _ = 1 := div_self hchoose_pos.ne'

/-! ### Expected value of the sample maximum and estimator $\widehat{N}$ (Subsection 2.2) -/

/-- Expected value $\mathbb{E}[M] = \sum_{m = k}^{N} m \Pr(M = m)$ of the sample maximum. -/
@[expose] noncomputable def knownMinExpectedMax (N k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc k N, (m : ℝ) * knownMinMaxPMF N k m

lemma knownMinExpectedMax_def (N k : ℕ) :
    knownMinExpectedMax N k = ∑ m ∈ Finset.Icc k N, (m : ℝ) * knownMinMaxPMF N k m := rfl

/-- `knownMinExpectedMax N k` equals the uniform average of `sampleMax` over all $k$-subsets in
`knownMinSampleSpace N k` whenever $1 \le k \le N$. -/
theorem knownMinExpectedMax_eq_sampleSpace_avg {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    knownMinExpectedMax N k =
      ((Nat.choose N k : ℝ))⁻¹ *
        ∑ A ∈ knownMinSampleSpace N k,
          if hA : A.Nonempty then (sampleMax A hA : ℝ) else 0 := by
  classical
  have hchoose_ne : (Nat.choose N k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hkN)).ne'
  have hfiber :
      (∑ A ∈ knownMinSampleSpace N k,
          if hA : A.Nonempty then (sampleMax A hA : ℝ) else 0) =
        ∑ m ∈ Finset.Icc k N, (m : ℝ) * (knownMinMaxCount N k m : ℝ) := by
    have hmap : ∀ A ∈ knownMinSampleSpace N k,
        (if hA : A.Nonempty then sampleMax A hA else 0) ∈ Finset.Icc k N := by
      intro A hA
      obtain ⟨hne, hmem⟩ := sampleMax_mem_Icc hk hA
      simp [hne, hmem]
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt :
        (knownMinSampleSpace N k).filter
            (fun A ↦ (if hA : A.Nonempty then sampleMax A hA else 0) = m) =
          (knownMinSampleSpace N k).filter
            (fun A ↦ ∃ hA : A.Nonempty, sampleMax A hA = m) := by
      ext A
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hA
      obtain ⟨hne, _⟩ := sampleMax_mem_Icc hk hA
      simp [hne]
    have hterm :
        (∑ A ∈ (knownMinSampleSpace N k).filter
              (fun A ↦ (if hA : A.Nonempty then sampleMax A hA else 0) = m),
            if hA : A.Nonempty then (sampleMax A hA : ℝ) else 0) =
          ∑ _A ∈ (knownMinSampleSpace N k).filter
              (fun A ↦ ∃ hA : A.Nonempty, sampleMax A hA = m), (m : ℝ) := by
      refine Finset.sum_congr hfilt fun A hA ↦ ?_
      rw [Finset.mem_filter] at hA
      obtain ⟨hne, _⟩ := sampleMax_mem_Icc hk hA.1
      simp only [hne, ↓reduceDIte] at hA ⊢
      exact congrArg Nat.cast hA.2.2
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm, knownMinMaxCount_def]
  rw [knownMinExpectedMax_def, hfiber]
  apply mul_left_cancel₀ hchoose_ne
  rw [← mul_assoc, mul_inv_cancel₀ hchoose_ne, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [knownMinMaxPMF_def]
  field_simp [hchoose_ne]

/-- Main theorem of Subsection 2.2: for $1 \le k \le N$,
$\mathbb{E}[M] = \frac{k(N + 1)}{k + 1}$. -/
theorem knownMinExpectedMax_eq {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    knownMinExpectedMax N k = (k : ℝ) * ((N : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum_nat :
      (∑ m ∈ Finset.Icc k N, m * Nat.choose (m - 1) (k - 1)) =
        k * Nat.choose (N + 1) (k + 1) := by
    calc
      (∑ m ∈ Finset.Icc k N, m * Nat.choose (m - 1) (k - 1)) =
          ∑ m ∈ Finset.Icc k N, k * Nat.choose m k := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.sub_add_cancel hk] at h
        linarith
      _ = k * ∑ m ∈ Finset.Icc k N, Nat.choose m k := by rw [← Finset.mul_sum]
      _ = k * Nat.choose (N + 1) (k + 1) := by rw [hockey_stick_identity k N]
  have hchoose_succ :
      ((k + 1 : ℕ) : ℝ) * (Nat.choose (N + 1) (k + 1) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * (Nat.choose N k : ℝ) := by
    have h := Nat.add_one_mul_choose_eq N k
    have h' : (k + 1) * Nat.choose (N + 1) (k + 1) = (N + 1) * Nat.choose N k := by
      linarith
    exact_mod_cast h'
  calc
    knownMinExpectedMax N k =
        ∑ m ∈ Finset.Icc k N,
          (m : ℝ) * ((Nat.choose (m - 1) (k - 1) : ℝ) / (Nat.choose N k : ℝ)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [knownMinMaxPMF_eq_choose_div hk hm.1 hm.2]
    _ = ((∑ m ∈ Finset.Icc k N, m * Nat.choose (m - 1) (k - 1) : ℕ) : ℝ) /
          (Nat.choose N k : ℝ) := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, Nat.cast_sum]
      simp [Nat.cast_mul]
    _ = ((k * Nat.choose (N + 1) (k + 1) : ℕ) : ℝ) / (Nat.choose N k : ℝ) := by
      rw [hsum_nat]
    _ = (k : ℝ) * ((N : ℝ) + 1) / ((k : ℝ) + 1) := by
      rw [Nat.cast_mul]
      rw [div_eq_div_iff hchoose_pos.ne' hk1_pos.ne']
      calc
        (k : ℝ) * (Nat.choose (N + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) =
            (k : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.choose (N + 1) (k + 1) : ℝ)) := by
          push_cast
          ring
        _ = (k : ℝ) * (((N + 1 : ℕ) : ℝ) * (Nat.choose N k : ℝ)) := by rw [hchoose_succ]
        _ = (k : ℝ) * ((N : ℝ) + 1) * (Nat.choose N k : ℝ) := by
          push_cast
          ring

/-- Inversion relation from Subsection 2.2:
$N = \mathbb{E}[M](1 + 1/k) - 1$. -/
theorem nat_eq_knownMinExpectedMax_mul {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (N : ℝ) = knownMinExpectedMax N k * (1 + 1 / (k : ℝ)) - 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [knownMinExpectedMax_eq hk hkN]
  field_simp [hk_pos.ne', hk1_pos.ne']
  ring

/-- The known-minimum German Tank Problem estimator:
$\widehat{N}(m, k) = m(1 + 1/k) - 1$. -/
@[expose] noncomputable def knownMinEstimate (m k : ℝ) : ℝ :=
  m * (1 + 1 / k) - 1

lemma knownMinEstimate_def (m k : ℝ) :
    knownMinEstimate m k = m * (1 + 1 / k) - 1 := rfl

/-- Decomposition $\widehat{N}(m, k) - m = m / k - 1$ (Appendix A.2). -/
theorem knownMinEstimate_sub_eq (m k : ℝ) :
    knownMinEstimate m k - m = 1 * (m / k) + (-1) := by
  rw [knownMinEstimate_def]
  ring

/-- Unbiasedness of $\widehat{N}(M, k)$ (Remark 396):
$\mathbb{E}[\widehat{N}(M, k)] = N$ for all $1 \le k \le N$. -/
theorem knownMinEstimate_unbiased {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (∑ m ∈ Finset.Icc k N, knownMinEstimate (m : ℝ) (k : ℝ) * knownMinMaxPMF N k m) =
      (N : ℝ) := by
  calc
    (∑ m ∈ Finset.Icc k N, knownMinEstimate (m : ℝ) (k : ℝ) * knownMinMaxPMF N k m) =
        (∑ m ∈ Finset.Icc k N, (m : ℝ) * knownMinMaxPMF N k m) * (1 + 1 / (k : ℝ)) -
          ∑ m ∈ Finset.Icc k N, knownMinMaxPMF N k m := by
      simp_rw [knownMinEstimate_def, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        mul_right_comm]
    _ = knownMinExpectedMax N k * (1 + 1 / (k : ℝ)) - 1 := by
      rw [knownMinExpectedMax_def, sum_knownMinMaxPMF_eq_one hk hkN]
    _ = (N : ℝ) := (nat_eq_knownMinExpectedMax_mul hk hkN).symm

/-! ### Extreme-case and monotonicity checks (Section 2, lines 356 and 398) -/

/-- The estimator never underestimates below the observed maximum $m$ when $1 \le k \le m$. -/
theorem le_knownMinEstimate {m k : ℝ} (hk : 0 < k) (hkm : k ≤ m) :
    m ≤ knownMinEstimate m k := by
  rw [knownMinEstimate_def]
  have h1 : 1 ≤ m / k := (one_le_div hk).mpr hkm
  have hmul : m * (1 + 1 / k) = m + m / k := by ring
  linarith

/-- Single observation ($k = 1$): $\widehat{N}(m, 1) = 2m - 1$. -/
theorem knownMinEstimate_one (m : ℝ) :
    knownMinEstimate m 1 = 2 * m - 1 := by
  rw [knownMinEstimate_def]
  ring

/-- Two observations ($k = 2$): $\widehat{N}(m, 2) = \frac{3}{2}m - 1$. -/
theorem knownMinEstimate_two (m : ℝ) :
    knownMinEstimate m 2 = (3 / 2) * m - 1 := by
  rw [knownMinEstimate_def]
  ring

/-- Five observations ($k = 5$, Appendix A.3): $\widehat{N}(m, 5) = \frac{6}{5}m - 1$. -/
theorem knownMinEstimate_five (m : ℝ) :
    knownMinEstimate m 5 = (6 / 5) * m - 1 := by
  rw [knownMinEstimate_def]
  ring

/-- Complete census ($k = N$, forcing $m = N$): $\widehat{N}(N, N) = N$ for $N \ne 0$. -/
theorem knownMinEstimate_self {N : ℝ} (hN : N ≠ 0) :
    knownMinEstimate N N = N := by
  rw [knownMinEstimate_def]
  field_simp [hN]
  ring

/-- For fixed $k > 0$, $\widehat{N}(m, k)$ is strictly increasing in $m$. -/
theorem knownMinEstimate_strictMono_max {k m₁ m₂ : ℝ} (hk : 0 < k) (hm : m₁ < m₂) :
    knownMinEstimate m₁ k < knownMinEstimate m₂ k := by
  rw [knownMinEstimate_def, knownMinEstimate_def]
  have hpos : 0 < 1 + 1 / k := by positivity
  nlinarith

/-- For fixed $m > 0$, $\widehat{N}(m, k)$ is strictly decreasing in $k > 0$. -/
theorem knownMinEstimate_strictAnti_sampleSize {m k₁ k₂ : ℝ} (hm : 0 < m)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    knownMinEstimate m k₂ < knownMinEstimate m k₁ := by
  rw [knownMinEstimate_def, knownMinEstimate_def]
  have hdiv : 1 / k₂ < 1 / k₁ := one_div_lt_one_div_of_lt hk₁ hk
  nlinarith

end Papers.arxiv_2101_08162
