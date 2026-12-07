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
# German Tank Problem with Unknown Minimum

This module formalizes Section 3 (``) of Clark, Gonye, and Miller,
*Lessons from the German Tank Problem* (`arXiv:2101.08162v2`), deriving the probability mass
function of the sample spread $S = M_2 - M_1$, its expectation
$\mathbb{E}[S] = (N + 1)\frac{k - 1}{k + 1}$, the unbiased estimator
$\widehat{N} = s\left(1 + \frac{2}{k - 1}\right) - 1$, and its lower-bound and boundary
properties.

## Main declarations

- `Papers.arxiv_2101_08162.sampleMin`, `sampleMaxZ`, and `sampleSpread`: Minimum, maximum,
  and spread $s = m_2 - m_1$ of a nonempty sample in $\mathbb{Z}$.
- `Papers.arxiv_2101_08162.unknownMinSpreadCount_eq_sum` and `unknownMinSpreadCount_eq_mul`:
  Bijective fiber count of $k$-subsets of $\{N_1, \dots, N_2\}$ with spread $s$, giving
  $\sum_{m = N_1}^{N_2 - s} \binom{s - 1}{k - 2} = (N - s)\binom{s - 1}{k - 2}$.
- `Papers.arxiv_2101_08162.unknownMinSpreadPMF_eq_mul_div`: Exact probability mass function
  $\Pr(S = s) = \frac{(N - s)\binom{s - 1}{k - 2}}{\binom{N}{k}}$ for $k - 1 \le s \le N - 1$.
- `Papers.arxiv_2101_08162.unknownMinExpectedSpread_eq`: Closed-form expected spread
  $\mathbb{E}[S] = (N + 1)\frac{k - 1}{k + 1}$ via the decomposition $T_1 - (T_{21} - T_{22})$.
- `Papers.arxiv_2101_08162.unknownMinEstimate`: The estimator
  $\widehat{N}(s, k) = s(1 + 2/(k - 1)) - 1$, its unbiasedness `unknownMinEstimate_unbiased`,
  and lower bound `add_one_le_unknownMinEstimate`.

## Source correspondence

- `GTPv10.tex`: Section 3 (``, lines
  403–475), Subsections 3.1 and 3.2, and Remark at line 421.

## Formalization Notes

In `GTPv10.tex` (line 455), the decomposition of $T_2$ writes
`T_2 = T_{21} + T_{22}` instead of `T_2 = T_{21} - T_{22}` before immediately substituting the
correct signs into $\mathbb{E}[S] = T_1 + T_{22} - T_{21}$ at line 464. We keep
`unknownMinTerm21` and `unknownMinTerm22` separate so that
`unknownMinExpectedSpread` equals `unknownMinTerm1 - (unknownMinTerm21 - unknownMinTerm22)`.
-/

public section

namespace Papers.arxiv_2101_08162

open Finset MeasureTheory

/-! ### Sample minimum, maximum, spread, and support bounds -/

/-- The minimum observed serial number $m_1$ of a nonempty sample $A \subseteq \mathbb{Z}$. -/
@[expose] def sampleMin (A : Finset ℤ) (hA : A.Nonempty) : ℤ :=
  A.min' hA

lemma sampleMin_def (A : Finset ℤ) (hA : A.Nonempty) :
    sampleMin A hA = A.min' hA := rfl

lemma sampleMin_mem {A : Finset ℤ} (hA : A.Nonempty) :
    sampleMin A hA ∈ A :=
  Finset.min'_mem A hA

@[simp]
lemma le_sampleMin_iff {A : Finset ℤ} (hA : A.Nonempty) {m : ℤ} :
    m ≤ sampleMin A hA ↔ ∀ x ∈ A, m ≤ x :=
  Finset.le_min'_iff A hA

/-- The maximum observed serial number $m_2$ of a nonempty sample $A \subseteq \mathbb{Z}$. -/
@[expose] def sampleMaxZ (A : Finset ℤ) (hA : A.Nonempty) : ℤ :=
  A.max' hA

lemma sampleMaxZ_def (A : Finset ℤ) (hA : A.Nonempty) :
    sampleMaxZ A hA = A.max' hA := rfl

lemma sampleMaxZ_mem {A : Finset ℤ} (hA : A.Nonempty) :
    sampleMaxZ A hA ∈ A :=
  Finset.max'_mem A hA

@[simp]
lemma sampleMaxZ_le_iff {A : Finset ℤ} (hA : A.Nonempty) {m : ℤ} :
    sampleMaxZ A hA ≤ m ↔ ∀ x ∈ A, x ≤ m :=
  Finset.max'_le_iff A hA

lemma sampleMin_le_sampleMaxZ {A : Finset ℤ} (hA : A.Nonempty) :
    sampleMin A hA ≤ sampleMaxZ A hA :=
  Finset.min'_le_max' A hA

/-- The observed spread $s = m_2 - m_1$ of a nonempty sample $A \subseteq \mathbb{Z}$. -/
@[expose] def sampleSpread (A : Finset ℤ) (hA : A.Nonempty) : ℕ :=
  (sampleMaxZ A hA - sampleMin A hA).toNat

lemma sampleSpread_def (A : Finset ℤ) (hA : A.Nonempty) :
    sampleSpread A hA = (sampleMaxZ A hA - sampleMin A hA).toNat := rfl

lemma sampleSpread_eq_sub {A : Finset ℤ} (hA : A.Nonempty) :
    (sampleSpread A hA : ℤ) = sampleMaxZ A hA - sampleMin A hA := by
  have hle := sampleMin_le_sampleMaxZ hA
  rw [sampleSpread_def]
  omega

private lemma card_Icc_int_aux (a b : ℤ) :
    (Finset.Icc a b).card = (b - a + 1).toNat := by
  symm
  rw [← Finset.card_range (b - a + 1).toNat]
  refine Finset.card_bij (fun k _ ↦ a + (k : ℤ)) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro x hx
    rw [Finset.mem_Icc] at hx
    refine ⟨(x - a).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · omega

/-- For $2 \le k$, every $k$-element subset $A \subseteq \{N_1, \dots, N_2\}$ has spread
$s \in \{k - 1, \dots, N - 1\}$ where $N = (N_2 - N_1 + 1).\text{toNat}$. -/
theorem sampleSpread_mem_Icc {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k) {A : Finset ℤ}
    (hA : A ∈ unknownMinSampleSpace N₁ N₂ k) :
    ∃ hne : A.Nonempty,
      sampleSpread A hne ∈ Finset.Icc (k - 1) ((N₂ - N₁ + 1).toNat - 1) := by
  rw [mem_unknownMinSampleSpace] at hA
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hne, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have hsub : A ⊆ Finset.Icc (sampleMin A hne) (sampleMaxZ A hne) := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨(le_sampleMin_iff hne).mp le_rfl x hx, (sampleMaxZ_le_iff hne).mp le_rfl x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [hA.2, card_Icc_int_aux] at hcard
    have hs := sampleSpread_eq_sub hne
    omega
  · have hmin_ge : N₁ ≤ sampleMin A hne :=
      (Finset.mem_Icc.mp (hA.1 (sampleMin_mem hne))).1
    have hmax_le : sampleMaxZ A hne ≤ N₂ :=
      (Finset.mem_Icc.mp (hA.1 (sampleMaxZ_mem hne))).2
    have hs := sampleSpread_eq_sub hne
    omega

/-- Complete census ($k = N$, Section 3): when $2 \le N = (N_2 - N_1 + 1).\text{toNat}$, the sole
$N$-element subset of $\{N_1, \dots, N_2\}$ has spread $N - 1$. -/
theorem sampleSpread_eq_of_mem_unknownMinSampleSpace_self {N₁ N₂ : ℤ}
    (hN : 2 ≤ (N₂ - N₁ + 1).toNat) {A : Finset ℤ}
    (hA : A ∈ unknownMinSampleSpace N₁ N₂ (N₂ - N₁ + 1).toNat) :
    ∃ hne : A.Nonempty, sampleSpread A hne = (N₂ - N₁ + 1).toNat - 1 := by
  obtain ⟨hne, hmem⟩ := sampleSpread_mem_Icc hN hA
  rw [Finset.mem_Icc] at hmem
  exact ⟨hne, by omega⟩

/-! ### Counting samples with given spread (Subsection 3.1) -/

/-- Number of $k$-element subsets of $\{N_1, \dots, N_2\}$ with spread $s$. -/
@[expose] def unknownMinSpreadCount (N₁ N₂ : ℤ) (k s : ℕ) : ℕ :=
  ((unknownMinSampleSpace N₁ N₂ k).filter
    (fun A ↦ ∃ hA : A.Nonempty, sampleSpread A hA = s)).card

lemma unknownMinSpreadCount_def (N₁ N₂ : ℤ) (k s : ℕ) :
    unknownMinSpreadCount N₁ N₂ k s =
      ((unknownMinSampleSpace N₁ N₂ k).filter
        (fun A ↦ ∃ hA : A.Nonempty, sampleSpread A hA = s)).card := rfl

/-- Zero probability of observing spread $s < k - 1$ when $2 \le k$. -/
theorem unknownMinSpreadCount_eq_zero_of_lt {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k)
    (hs : s < k - 1) :
    unknownMinSpreadCount N₁ N₂ k s = 0 := by
  rw [unknownMinSpreadCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hA
  rintro ⟨hne, rfl⟩
  obtain ⟨hne', hmem⟩ := sampleSpread_mem_Icc hk hA
  have hlo := (Finset.mem_Icc.mp hmem).1
  omega

/-- Zero probability of observing spread $s > N - 1$ when $2 \le k$. -/
theorem unknownMinSpreadCount_eq_zero_of_gt {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k)
    (hs : (N₂ - N₁ + 1).toNat - 1 < s) :
    unknownMinSpreadCount N₁ N₂ k s = 0 := by
  rw [unknownMinSpreadCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hA
  rintro ⟨hne, rfl⟩
  obtain ⟨hne', hmem⟩ := sampleSpread_mem_Icc hk hA
  have hhi := (Finset.mem_Icc.mp hmem).2
  omega

/-- Bijective fiber count for fixed minimum $m$ and spread $s$: the $k$-subsets of
$\{N_1, \dots, N_2\}$ with minimum $m$ and spread $s$ are in bijection with $(k - 2)$-subsets
of $\{m + 1, \dots, m + s - 1\}$, so there are $\binom{s - 1}{k - 2}$ such subsets. -/
private lemma card_fiber_min_spread {N₁ N₂ m : ℤ} {k s : ℕ} (hk : 2 ≤ k) (hks : k - 1 ≤ s)
    (hm : m ∈ Finset.Icc N₁ (N₂ - (s : ℤ))) :
    ((unknownMinSampleSpace N₁ N₂ k).filter
        (fun A ↦ ∃ hA : A.Nonempty, sampleMin A hA = m ∧ sampleSpread A hA = s)).card =
      Nat.choose (s - 1) (k - 2) := by
  classical
  rw [Finset.mem_Icc] at hm
  let inner := Finset.Icc (m + 1) (m + (s : ℤ) - 1)
  have hset :
      (unknownMinSampleSpace N₁ N₂ k).filter
          (fun A ↦ ∃ hA : A.Nonempty, sampleMin A hA = m ∧ sampleSpread A hA = s) =
        (inner.powersetCard (k - 2)).image (fun B ↦ insert m (insert (m + (s : ℤ)) B)) := by
    ext A
    simp only [Finset.mem_filter, mem_unknownMinSampleSpace, Finset.mem_image,
      Finset.mem_powersetCard, inner]
    constructor
    · rintro ⟨⟨hsubN, hcard⟩, hne, hmin, hspr⟩
      have hmax : sampleMaxZ A hne = m + (s : ℤ) := by
        have := sampleSpread_eq_sub hne
        omega
      have hmA : m ∈ A := hmin ▸ sampleMin_mem hne
      have hmsA : m + (s : ℤ) ∈ A := hmax ▸ sampleMaxZ_mem hne
      have hms_ne : m + (s : ℤ) ≠ m := by omega
      let B := (A.erase m).erase (m + (s : ℤ))
      refine ⟨B, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · simp only [B, Finset.mem_erase] at hx
        rw [Finset.mem_Icc]
        have hx_ge : m ≤ x := hmin ▸ (le_sampleMin_iff hne).mp le_rfl x hx.2.2
        have hx_le : x ≤ m + (s : ℤ) := hmax ▸ (sampleMaxZ_le_iff hne).mp le_rfl x hx.2.2
        omega
      · dsimp only [B]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hms_ne, hmsA⟩),
          Finset.card_erase_of_mem hmA, hcard]
        omega
      · dsimp only [B]
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hms_ne, hmsA⟩),
          Finset.insert_erase hmA]
    · rintro ⟨B, ⟨hsubB, hcardB⟩, rfl⟩
      have hms_notB : m + (s : ℤ) ∉ B := fun h ↦ by
        have := (Finset.mem_Icc.mp (hsubB h)).2
        omega
      have hm_not_ins : m ∉ insert (m + (s : ℤ)) B := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · omega
        · have := (Finset.mem_Icc.mp (hsubB h)).1
          omega
      have hne : (insert m (insert (m + (s : ℤ)) B)).Nonempty :=
        Finset.insert_nonempty m _
      have hsubN : insert m (insert (m + (s : ℤ)) B) ⊆ Finset.Icc N₁ N₂ := by
        intro x hx
        simp only [Finset.mem_insert] at hx
        rw [Finset.mem_Icc]
        rcases hx with rfl | rfl | hxB
        · omega
        · omega
        · have := Finset.mem_Icc.mp (hsubB hxB)
          omega
      have hmin_eq : sampleMin (insert m (insert (m + (s : ℤ)) B)) hne = m := by
        apply le_antisymm
        · exact (le_sampleMin_iff hne).mp le_rfl m (Finset.mem_insert_self m _)
        · rw [le_sampleMin_iff]
          intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxB
          · exact le_rfl
          · omega
          · have := (Finset.mem_Icc.mp (hsubB hxB)).1
            omega
      have hmax_eq : sampleMaxZ (insert m (insert (m + (s : ℤ)) B)) hne = m + (s : ℤ) := by
        apply le_antisymm
        · rw [sampleMaxZ_le_iff]
          intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxB
          · omega
          · exact le_rfl
          · have := (Finset.mem_Icc.mp (hsubB hxB)).2
            omega
        · exact (sampleMaxZ_le_iff hne).mp le_rfl (m + (s : ℤ))
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      refine ⟨⟨hsubN, ?_⟩, hne, hmin_eq, ?_⟩
      · rw [Finset.card_insert_of_notMem hm_not_ins,
          Finset.card_insert_of_notMem hms_notB, hcardB]
        omega
      · rw [sampleSpread_def, hmax_eq, hmin_eq]
        omega
  rw [hset, Finset.card_image_of_injOn, Finset.card_powersetCard]
  · dsimp only [inner]
    rw [card_Icc_int_aux]
    congr 1
    omega
  · intro B₁ hB₁ B₂ hB₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
    have hmem_ext : ∀ B ∈ ({B₁, B₂} : Set (Finset ℤ)),
        ∀ x ∈ B, m < x ∧ x < m + (s : ℤ) := by
      rintro B (rfl | rfl) x hx
      · have := Finset.mem_Icc.mp (hB₁.1 hx); omega
      · have := Finset.mem_Icc.mp (hB₂.1 hx); omega
    ext x
    constructor <;> intro hx
    · have h1 := hmem_ext B₁ (Set.mem_insert _ _) x hx
      have h2 : x ∈ insert m (insert (m + (s : ℤ)) B₂) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      simp only [Finset.mem_insert] at h2
      rcases h2 with rfl | rfl | h2 <;> [omega; omega; exact h2]
    · have h1 := hmem_ext B₂ (Set.mem_insert_of_mem _ rfl) x hx
      have h2 : x ∈ insert m (insert (m + (s : ℤ)) B₁) :=
        hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      simp only [Finset.mem_insert] at h2
      rcases h2 with rfl | rfl | h2 <;> [omega; omega; exact h2]

/-- First equality of Subsection 3.1 (`GTPv10.tex:428`): the number of $k$-subsets of
$\{N_1, \dots, N_2\}$ with spread $s$ equals
$\sum_{m = N_1}^{N_2 - s} \binom{s - 1}{k - 2}$. -/
theorem unknownMinSpreadCount_eq_sum {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k) (hks : k - 1 ≤ s) :
    unknownMinSpreadCount N₁ N₂ k s =
      ∑ _m ∈ Finset.Icc N₁ (N₂ - (s : ℤ)), Nat.choose (s - 1) (k - 2) := by
  classical
  have hmaps :
      ∀ A ∈ (unknownMinSampleSpace N₁ N₂ k).filter
          (fun A ↦ ∃ hA : A.Nonempty, sampleSpread A hA = s),
        (if hA : A.Nonempty then sampleMin A hA else N₁) ∈
          Finset.Icc N₁ (N₂ - (s : ℤ)) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rcases hA with ⟨hA_sp, hne, hspr⟩
    rw [mem_unknownMinSampleSpace] at hA_sp
    simp only [hne, ↓reduceDIte, Finset.mem_Icc]
    have hmin_ge : N₁ ≤ sampleMin A hne :=
      (Finset.mem_Icc.mp (hA_sp.1 (sampleMin_mem hne))).1
    have hmax_le : sampleMaxZ A hne ≤ N₂ :=
      (Finset.mem_Icc.mp (hA_sp.1 (sampleMaxZ_mem hne))).2
    have hdiff := sampleSpread_eq_sub hne
    omega
  rw [unknownMinSpreadCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← card_fiber_min_spread hk hks hm]
  congr 1
  ext A
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA_sp, hne, hspr⟩, hmin⟩
    simp only [hne, ↓reduceDIte] at hmin
    exact ⟨hA_sp, hne, hmin, hspr⟩
  · rintro ⟨hA_sp, hne, hmin, hspr⟩
    refine ⟨⟨hA_sp, hne, hspr⟩, ?_⟩
    simp [hne, hmin]

/-- Second and third equalities of Subsection 3.1 (`GTPv10.tex:428`):
for $2 \le k$ and $k - 1 \le s \le N - 1$ (where $N = (N_2 - N_1 + 1).\text{toNat}$),
$\text{unknownMinSpreadCount } N_1\ N_2\ k\ s = (N - s)\binom{s - 1}{k - 2}$. -/
theorem unknownMinSpreadCount_eq_mul {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k) (hks : k - 1 ≤ s) :
    unknownMinSpreadCount N₁ N₂ k s =
      ((N₂ - N₁ + 1).toNat - s) * Nat.choose (s - 1) (k - 2) := by
  rw [unknownMinSpreadCount_eq_sum hk hks, Finset.sum_const, smul_eq_mul, card_Icc_int_aux]
  congr 1
  omega

/-! ### Probability mass function of the sample spread -/

/-- The probability mass function $\Pr(S = s)$ of the sample spread $S = M_2 - M_1$ when
drawing $k$ distinct serial numbers uniformly from $\{N_1, \dots, N_2\}$. -/
@[expose] noncomputable def unknownMinSpreadPMF (N₁ N₂ : ℤ) (k s : ℕ) : ℝ :=
  (unknownMinSpreadCount N₁ N₂ k s : ℝ) /
    (Nat.choose (N₂ - N₁ + 1).toNat k : ℝ)

lemma unknownMinSpreadPMF_def (N₁ N₂ : ℤ) (k s : ℕ) :
    unknownMinSpreadPMF N₁ N₂ k s =
      (unknownMinSpreadCount N₁ N₂ k s : ℝ) /
        (Nat.choose (N₂ - N₁ + 1).toNat k : ℝ) := rfl

/-- Connection between `unknownMinSpreadPMF` and `unknownMinUniformMeasure`. -/
theorem unknownMinSpreadPMF_eq_uniformMeasure (N₁ N₂ : ℤ) (k s : ℕ) :
    unknownMinSpreadPMF N₁ N₂ k s =
      (unknownMinUniformMeasure N₁ N₂ k
        {A | ∃ hA : A.Nonempty, sampleSpread A hA = s}).toReal := by
  classical
  rw [unknownMinSpreadPMF_def, unknownMinUniformMeasure_apply, unknownMinSpreadCount_def,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rfl

/-- Outside $k - 1 \le s \le N - 1$, $\Pr(S = s) = 0$. -/
theorem unknownMinSpreadPMF_eq_zero_of_not_mem_Icc {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k)
    (hs : s ∉ Finset.Icc (k - 1) ((N₂ - N₁ + 1).toNat - 1)) :
    unknownMinSpreadPMF N₁ N₂ k s = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hlt | hgt
  · simp [unknownMinSpreadPMF_def, unknownMinSpreadCount_eq_zero_of_lt hk hlt]
  · simp [unknownMinSpreadPMF_def, unknownMinSpreadCount_eq_zero_of_gt hk hgt]

/-- First equality of Subsection 3.1 (`GTPv10.tex:428`) for the spread PMF:
$\Pr(S = s) = \left(\sum_{m = N_1}^{N_2 - s} \binom{s - 1}{k - 2}\right) / \binom{N}{k}$
when $2 \le k$ and $k - 1 \le s$. -/
theorem unknownMinSpreadPMF_eq_sum_div {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k) (hks : k - 1 ≤ s) :
    unknownMinSpreadPMF N₁ N₂ k s =
      ((∑ _m ∈ Finset.Icc N₁ (N₂ - (s : ℤ)), Nat.choose (s - 1) (k - 2) : ℕ) : ℝ) /
        (Nat.choose (N₂ - N₁ + 1).toNat k : ℝ) := by
  rw [unknownMinSpreadPMF_def, unknownMinSpreadCount_eq_sum hk hks]

/-- Main theorem of Subsection 3.1 (`GTPv10.tex:428`): for $2 \le k$ and
$k - 1 \le s \le N - 1$ (with $N = (N_2 - N_1 + 1).\text{toNat}$),
$\Pr(S = s) = \frac{(N - s)\binom{s - 1}{k - 2}}{\binom{N}{k}}$. -/
theorem unknownMinSpreadPMF_eq_mul_div {N₁ N₂ : ℤ} {k s : ℕ} (hk : 2 ≤ k) (hks : k - 1 ≤ s)
    (hsN : s ≤ (N₂ - N₁ + 1).toNat - 1) :
    unknownMinSpreadPMF N₁ N₂ k s =
      (((N₂ - N₁ + 1).toNat : ℝ) - (s : ℝ)) * (Nat.choose (s - 1) (k - 2) : ℝ) /
        (Nat.choose (N₂ - N₁ + 1).toNat k : ℝ) := by
  have hs_le : s ≤ (N₂ - N₁ + 1).toNat := by omega
  rw [unknownMinSpreadPMF_def, unknownMinSpreadCount_eq_mul hk hks, Nat.cast_mul,
    Nat.cast_sub hs_le]

private lemma unknownMinSpread_filter_eq (N₁ N₂ : ℤ) {k : ℕ} (hk : 2 ≤ k) (s : ℕ)
    [DecidablePred (fun A : Finset ℤ ↦
      (if hA : A.Nonempty then sampleSpread A hA else 0) = s)]
    [DecidablePred (fun A : Finset ℤ ↦ ∃ hA : A.Nonempty, sampleSpread A hA = s)] :
    (unknownMinSampleSpace N₁ N₂ k).filter
        (fun A ↦ (if hA : A.Nonempty then sampleSpread A hA else 0) = s) =
      (unknownMinSampleSpace N₁ N₂ k).filter
        (fun A ↦ ∃ hA : A.Nonempty, sampleSpread A hA = s) := by
  ext A
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hA
  obtain ⟨hne, _⟩ := sampleSpread_mem_Icc hk hA
  simp [hne]

/-- The spread probabilities $\Pr(S = s)$ over $s \in \{k - 1, \dots, N - 1\}$ sum to $1$. -/
theorem sum_unknownMinSpreadPMF_eq_one {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hkN : k ≤ (N₂ - N₁ + 1).toNat) :
    (∑ s ∈ Finset.Icc (k - 1) ((N₂ - N₁ + 1).toNat - 1),
      unknownMinSpreadPMF N₁ N₂ k s) = 1 := by
  classical
  let N := (N₂ - N₁ + 1).toNat
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hpart :
      (∑ s ∈ Finset.Icc (k - 1) (N - 1), unknownMinSpreadCount N₁ N₂ k s) =
        (unknownMinSampleSpace N₁ N₂ k).card := by
    have hmaps : ∀ A ∈ unknownMinSampleSpace N₁ N₂ k,
        (if hA : A.Nonempty then sampleSpread A hA else 0) ∈ Finset.Icc (k - 1) (N - 1) := by
      intro A hA
      obtain ⟨hne, hmem⟩ := sampleSpread_mem_Icc hk hA
      simpa [hne] using hmem
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [unknownMinSpreadCount_def]
    congr 1
    exact (unknownMinSpread_filter_eq N₁ N₂ hk s).symm
  calc
    (∑ s ∈ Finset.Icc (k - 1) (N - 1), unknownMinSpreadPMF N₁ N₂ k s) =
        ((∑ s ∈ Finset.Icc (k - 1) (N - 1), unknownMinSpreadCount N₁ N₂ k s : ℕ) : ℝ) /
          (Nat.choose N k : ℝ) := by
      simp_rw [unknownMinSpreadPMF_def]
      rw [← Finset.sum_div, Nat.cast_sum]
    _ = (Nat.choose N k : ℝ) / (Nat.choose N k : ℝ) := by
      rw [hpart, card_unknownMinSampleSpace]
    _ = 1 := div_self hchoose_pos.ne'

/-! ### Expected value of the spread and estimator $\widehat{N}$ (Subsection 3.2) -/

/-- Expected value $\mathbb{E}[S] = \sum_{s = k - 1}^{N - 1} s \Pr(S = s)$ of the sample
spread. -/
@[expose] noncomputable def unknownMinExpectedSpread (N₁ N₂ : ℤ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc (k - 1) ((N₂ - N₁ + 1).toNat - 1),
    (s : ℝ) * unknownMinSpreadPMF N₁ N₂ k s

lemma unknownMinExpectedSpread_def (N₁ N₂ : ℤ) (k : ℕ) :
    unknownMinExpectedSpread N₁ N₂ k =
      ∑ s ∈ Finset.Icc (k - 1) ((N₂ - N₁ + 1).toNat - 1),
        (s : ℝ) * unknownMinSpreadPMF N₁ N₂ k s := rfl

/-- `unknownMinExpectedSpread` equals the uniform average of `sampleSpread` over
`unknownMinSampleSpace N₁ N₂ k` whenever $2 \le k \le (N_2 - N_1 + 1).\text{toNat}$. -/
theorem unknownMinExpectedSpread_eq_sampleSpace_avg {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hkN : k ≤ (N₂ - N₁ + 1).toNat) :
    unknownMinExpectedSpread N₁ N₂ k =
      ((Nat.choose (N₂ - N₁ + 1).toNat k : ℝ))⁻¹ *
        ∑ A ∈ unknownMinSampleSpace N₁ N₂ k,
          if hA : A.Nonempty then (sampleSpread A hA : ℝ) else 0 := by
  classical
  let N := (N₂ - N₁ + 1).toNat
  have hchoose_ne : (Nat.choose N k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hkN)).ne'
  have hfiber :
      (∑ A ∈ unknownMinSampleSpace N₁ N₂ k,
          if hA : A.Nonempty then (sampleSpread A hA : ℝ) else 0) =
        ∑ s ∈ Finset.Icc (k - 1) (N - 1),
          (s : ℝ) * (unknownMinSpreadCount N₁ N₂ k s : ℝ) := by
    have hmap : ∀ A ∈ unknownMinSampleSpace N₁ N₂ k,
        (if hA : A.Nonempty then sampleSpread A hA else 0) ∈ Finset.Icc (k - 1) (N - 1) := by
      intro A hA
      obtain ⟨hne, hmem⟩ := sampleSpread_mem_Icc hk hA
      simpa [hne] using hmem
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hterm :
        (∑ A ∈ (unknownMinSampleSpace N₁ N₂ k).filter
              (fun A ↦ (if hA : A.Nonempty then sampleSpread A hA else 0) = s),
            if hA : A.Nonempty then (sampleSpread A hA : ℝ) else 0) =
          ∑ _A ∈ (unknownMinSampleSpace N₁ N₂ k).filter
              (fun A ↦ ∃ hA : A.Nonempty, sampleSpread A hA = s), (s : ℝ) := by
      refine Finset.sum_congr (unknownMinSpread_filter_eq N₁ N₂ hk s) fun A hA ↦ ?_
      rw [Finset.mem_filter] at hA
      obtain ⟨hne, _⟩ := sampleSpread_mem_Icc hk hA.1
      simp only [hne, ↓reduceDIte] at hA ⊢
      exact congrArg Nat.cast hA.2.2
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_comm, unknownMinSpreadCount_def]
  rw [unknownMinExpectedSpread_def, hfiber]
  apply mul_left_cancel₀ hchoose_ne
  rw [← mul_assoc, mul_inv_cancel₀ hchoose_ne, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [unknownMinSpreadPMF_def]
  dsimp only [N] at hchoose_ne ⊢
  field_simp [hchoose_ne]

/-- The first sum $T_1 = \binom{N}{k}^{-1} N(k - 1) \sum_{s = k - 1}^{N - 1} \binom{s}{k - 1}$
in Subsection 3.2 (`GTPv10.tex:446–448`). -/
@[expose] noncomputable def unknownMinTerm1 (N k : ℕ) : ℝ :=
  ((Nat.choose N k : ℝ))⁻¹ * (N : ℝ) * ((k : ℝ) - 1) *
    ∑ s ∈ Finset.Icc (k - 1) (N - 1), (Nat.choose s (k - 1) : ℝ)

lemma unknownMinTerm1_def (N k : ℕ) :
    unknownMinTerm1 N k =
      ((Nat.choose N k : ℝ))⁻¹ * (N : ℝ) * ((k : ℝ) - 1) *
        ∑ s ∈ Finset.Icc (k - 1) (N - 1), (Nat.choose s (k - 1) : ℝ) := rfl

/-- The sub-sum $T_{21} = \binom{N}{k}^{-1} \sum_{s = k - 1}^{N - 1} k(k - 1) \binom{s + 1}{k}$
in Subsection 3.2 (`GTPv10.tex:455, 460–462`). -/
@[expose] noncomputable def unknownMinTerm21 (N k : ℕ) : ℝ :=
  ((Nat.choose N k : ℝ))⁻¹ *
    ∑ s ∈ Finset.Icc (k - 1) (N - 1), (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (s + 1) k : ℝ)

lemma unknownMinTerm21_def (N k : ℕ) :
    unknownMinTerm21 N k =
      ((Nat.choose N k : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc (k - 1) (N - 1),
          (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (s + 1) k : ℝ) := rfl

/-- The sub-sum $T_{22} = \binom{N}{k}^{-1} \sum_{s = k - 1}^{N - 1} (k - 1) \binom{s}{k - 1}$
in Subsection 3.2 (`GTPv10.tex:455, 458`). -/
@[expose] noncomputable def unknownMinTerm22 (N k : ℕ) : ℝ :=
  ((Nat.choose N k : ℝ))⁻¹ *
    ∑ s ∈ Finset.Icc (k - 1) (N - 1), ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ)

lemma unknownMinTerm22_def (N k : ℕ) :
    unknownMinTerm22 N k =
      ((Nat.choose N k : ℝ))⁻¹ *
        ∑ s ∈ Finset.Icc (k - 1) (N - 1), ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ) := rfl

/-- Evaluation of $T_1 = N(k - 1)$ (`GTPv10.tex:448`). -/
theorem unknownMinTerm1_eq {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    unknownMinTerm1 N k = (N : ℝ) * ((k : ℝ) - 1) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hsum :
      (∑ s ∈ Finset.Icc (k - 1) (N - 1), (Nat.choose s (k - 1) : ℝ)) =
        (Nat.choose N k : ℝ) := by
    norm_cast
    rw [hockey_stick_identity_general (k - 1) (N - 1),
      Nat.sub_add_cancel (show 1 ≤ N by omega), Nat.sub_add_cancel (show 1 ≤ k by omega)]
  rw [unknownMinTerm1_def, hsum]
  field_simp [hchoose_pos.ne']

/-- Evaluation of $T_{22} = k - 1$ (`GTPv10.tex:458`). -/
theorem unknownMinTerm22_eq {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    unknownMinTerm22 N k = (k : ℝ) - 1 := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hsum :
      (∑ s ∈ Finset.Icc (k - 1) (N - 1), (Nat.choose s (k - 1) : ℝ)) =
        (Nat.choose N k : ℝ) := by
    norm_cast
    rw [hockey_stick_identity_general (k - 1) (N - 1),
      Nat.sub_add_cancel (show 1 ≤ N by omega), Nat.sub_add_cancel (show 1 ≤ k by omega)]
  rw [unknownMinTerm22_def, ← Finset.mul_sum, hsum]
  field_simp [hchoose_pos.ne']

/-- Evaluation of $T_{21} = \binom{N}{k}^{-1} k(k - 1)\binom{N + 1}{k + 1}$
(`GTPv10.tex:462`). -/
theorem unknownMinTerm21_eq {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    unknownMinTerm21 N k =
      ((Nat.choose N k : ℝ))⁻¹ * (k : ℝ) * ((k : ℝ) - 1) *
        (Nat.choose (N + 1) (k + 1) : ℝ) := by
  have hshift :
      (∑ s ∈ Finset.Icc (k - 1) (N - 1), (Nat.choose (s + 1) k : ℝ)) =
        (Nat.choose (N + 1) (k + 1) : ℝ) := by
    norm_cast
    have hbij :
        (∑ s ∈ Finset.Icc (k - 1) (N - 1), Nat.choose (s + 1) k) =
          ∑ w ∈ Finset.Icc k N, Nat.choose w k := by
      refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ _ s₂ _ h; omega
      · intro w hw; rw [Finset.mem_Icc] at hw
        exact ⟨w - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij, hockey_stick_identity_general k N]
  rw [unknownMinTerm21_def, ← Finset.mul_sum, hshift]
  ring

/-- Termwise algebraic decomposition in Subsection 3.2 (`GTPv10.tex:441–455`):
$s(N - s)\binom{s - 1}{k - 2}$ equals
$N(k - 1)\binom{s}{k - 1} - \left(k(k - 1)\binom{s + 1}{k} - (k - 1)\binom{s}{k - 1}\right)$. -/
private lemma spread_summand_decomp {N k s : ℕ} (hk : 2 ≤ k) (hks : k - 1 ≤ s) :
    (s : ℝ) * ((N : ℝ) - (s : ℝ)) * (Nat.choose (s - 1) (k - 2) : ℝ) =
      (N : ℝ) * ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ) -
        ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (s + 1) k : ℝ) -
          ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ)) := by
  have h1_nat : s * Nat.choose (s - 1) (k - 2) = (k - 1) * Nat.choose s (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (s - 1) (k - 2)
    rw [Nat.sub_add_cancel (show 1 ≤ s by omega), show k - 2 + 1 = k - 1 by omega] at h
    linarith
  have h2_nat : (s + 1) * Nat.choose s (k - 1) = k * Nat.choose (s + 1) k := by
    have h := Nat.add_one_mul_choose_eq s (k - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
    linarith
  have h1 : (s : ℝ) * (Nat.choose (s - 1) (k - 2) : ℝ) =
      ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ) := by
    have hcast : ((s * Nat.choose (s - 1) (k - 2) : ℕ) : ℝ) =
        (((k - 1) * Nat.choose s (k - 1) : ℕ) : ℝ) := congrArg Nat.cast h1_nat
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hcast
    exact hcast
  have h2 : ((s : ℝ) + 1) * (Nat.choose s (k - 1) : ℝ) =
      (k : ℝ) * (Nat.choose (s + 1) k : ℝ) := by
    have hcast : (((s + 1) * Nat.choose s (k - 1) : ℕ) : ℝ) =
        ((k * Nat.choose (s + 1) k : ℕ) : ℝ) := congrArg Nat.cast h2_nat
    push_cast at hcast
    exact hcast
  calc
    (s : ℝ) * ((N : ℝ) - (s : ℝ)) * (Nat.choose (s - 1) (k - 2) : ℝ) =
        (N : ℝ) * ((s : ℝ) * (Nat.choose (s - 1) (k - 2) : ℝ)) -
          (s : ℝ) * ((s : ℝ) * (Nat.choose (s - 1) (k - 2) : ℝ)) := by ring
    _ = (N : ℝ) * ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ) -
          (((k : ℝ) - 1) * (((s : ℝ) + 1) * (Nat.choose s (k - 1) : ℝ)) -
            ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ)) := by rw [h1]; ring
    _ = (N : ℝ) * ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ) -
          ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (s + 1) k : ℝ) -
            ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ)) := by rw [h2]; ring

/-- Exact decomposition $\mathbb{E}[S] = T_1 - (T_{21} - T_{22})$ (`GTPv10.tex:443, 464`). -/
theorem unknownMinExpectedSpread_eq_term_decomp {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hkN : k ≤ (N₂ - N₁ + 1).toNat) :
    let N := (N₂ - N₁ + 1).toNat
    unknownMinExpectedSpread N₁ N₂ k =
      unknownMinTerm1 N k - (unknownMinTerm21 N k - unknownMinTerm22 N k) := by
  intro N
  have hchoose_ne : (Nat.choose N k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hkN)).ne'
  calc
    unknownMinExpectedSpread N₁ N₂ k =
        ((Nat.choose N k : ℝ))⁻¹ *
          ∑ s ∈ Finset.Icc (k - 1) (N - 1),
            (s : ℝ) * ((N : ℝ) - (s : ℝ)) * (Nat.choose (s - 1) (k - 2) : ℝ) := by
      rw [unknownMinExpectedSpread_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [unknownMinSpreadPMF_eq_mul_div hk hs.1 hs.2]
      dsimp only [N] at hchoose_ne ⊢
      field_simp [hchoose_ne]
    _ = ((Nat.choose N k : ℝ))⁻¹ *
          ∑ s ∈ Finset.Icc (k - 1) (N - 1),
            ((N : ℝ) * ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ) -
              ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (s + 1) k : ℝ) -
                ((k : ℝ) - 1) * (Nat.choose s (k - 1) : ℝ))) := by
      congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs; exact spread_summand_decomp hk hs.1
    _ = unknownMinTerm1 N k - (unknownMinTerm21 N k - unknownMinTerm22 N k) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, unknownMinTerm1_def,
        unknownMinTerm21_def, unknownMinTerm22_def]; ring

/-- Main theorem of Subsection 3.2 (`GTPv10.tex:472`): for $2 \le k \le N$,
$\mathbb{E}[S] = (N + 1)\frac{k - 1}{k + 1}$. -/
theorem unknownMinExpectedSpread_eq {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hkN : k ≤ (N₂ - N₁ + 1).toNat) :
    unknownMinExpectedSpread N₁ N₂ k =
      (((N₂ - N₁ + 1).toNat : ℝ) + 1) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
  let N := (N₂ - N₁ + 1).toNat
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hchoose_succ :
      ((k : ℝ) + 1) * (Nat.choose (N + 1) (k + 1) : ℝ) =
        ((N : ℝ) + 1) * (Nat.choose N k : ℝ) := by
    have h := Nat.add_one_mul_choose_eq N k
    have h' : (k + 1) * Nat.choose (N + 1) (k + 1) = (N + 1) * Nat.choose N k := by linarith
    exact_mod_cast h'
  have hT21 :
      unknownMinTerm21 N k =
        (k : ℝ) * ((k : ℝ) - 1) * (((N : ℝ) + 1) / ((k : ℝ) + 1)) := by
    rw [unknownMinTerm21_eq hk hkN, ← mul_div_assoc, eq_div_iff hk1_pos.ne']
    dsimp only [N]
    calc
      ((Nat.choose N k : ℝ))⁻¹ * (k : ℝ) * ((k : ℝ) - 1) *
          (Nat.choose (N + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) =
          ((Nat.choose N k : ℝ))⁻¹ * (k : ℝ) * ((k : ℝ) - 1) *
            (((k : ℝ) + 1) * (Nat.choose (N + 1) (k + 1) : ℝ)) := by ring
      _ = ((Nat.choose N k : ℝ))⁻¹ * (k : ℝ) * ((k : ℝ) - 1) *
            (((N : ℝ) + 1) * (Nat.choose N k : ℝ)) := by rw [hchoose_succ]
      _ = (k : ℝ) * ((k : ℝ) - 1) * ((N : ℝ) + 1) := by field_simp [hchoose_pos.ne']
  rw [unknownMinExpectedSpread_eq_term_decomp hk hkN, unknownMinTerm1_eq hk hkN,
    unknownMinTerm22_eq hk hkN, hT21]
  field_simp [hk1_pos.ne']; ring

/-- Inversion relation from Subsection 3.2 (`GTPv10.tex:474`):
$N = \mathbb{E}[S]\left(1 + \frac{2}{k - 1}\right) - 1$. -/
theorem nat_eq_unknownMinExpectedSpread_mul {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hkN : k ≤ (N₂ - N₁ + 1).toNat) :
    ((N₂ - N₁ + 1).toNat : ℝ) =
      unknownMinExpectedSpread N₁ N₂ k * (1 + 2 / ((k : ℝ) - 1)) - 1 := by
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [unknownMinExpectedSpread_eq hk hkN]
  field_simp [hk_sub_pos.ne', hk1_pos.ne']; ring

/-- The unknown-minimum German Tank Problem estimator (`GTPv10.tex:341, 419, 474`):
$\widehat{N}(s, k) = s\left(1 + \frac{2}{k - 1}\right) - 1$. -/
@[expose] noncomputable def unknownMinEstimate (s k : ℝ) : ℝ :=
  s * (1 + 2 / (k - 1)) - 1

lemma unknownMinEstimate_def (s k : ℝ) :
    unknownMinEstimate s k = s * (1 + 2 / (k - 1)) - 1 := rfl

/-- Equivalent fractional form $\widehat{N}(s, k) = \frac{k + 1}{k - 1}s - 1$
(`GTPv10.tex:474`). -/
theorem unknownMinEstimate_eq_frac {s k : ℝ} (hk : k ≠ 1) :
    unknownMinEstimate s k = (k + 1) / (k - 1) * s - 1 := by
  have hsub : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  rw [unknownMinEstimate_def]
  field_simp [hsub]
  ring

/-- Unbiasedness of $\widehat{N}(S, k)$ for all $2 \le k \le N$. -/
theorem unknownMinEstimate_unbiased {N₁ N₂ : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hkN : k ≤ (N₂ - N₁ + 1).toNat) :
    (∑ s ∈ Finset.Icc (k - 1) ((N₂ - N₁ + 1).toNat - 1),
      unknownMinEstimate (s : ℝ) (k : ℝ) * unknownMinSpreadPMF N₁ N₂ k s) =
      ((N₂ - N₁ + 1).toNat : ℝ) := by
  let N := (N₂ - N₁ + 1).toNat
  calc
    (∑ s ∈ Finset.Icc (k - 1) (N - 1),
        unknownMinEstimate (s : ℝ) (k : ℝ) * unknownMinSpreadPMF N₁ N₂ k s) =
        (∑ s ∈ Finset.Icc (k - 1) (N - 1),
          (s : ℝ) * unknownMinSpreadPMF N₁ N₂ k s) * (1 + 2 / ((k : ℝ) - 1)) -
          ∑ s ∈ Finset.Icc (k - 1) (N - 1), unknownMinSpreadPMF N₁ N₂ k s := by
      simp_rw [unknownMinEstimate_def, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        mul_right_comm]
    _ = unknownMinExpectedSpread N₁ N₂ k * (1 + 2 / ((k : ℝ) - 1)) - 1 := by
      rw [unknownMinExpectedSpread_def, sum_unknownMinSpreadPMF_eq_one hk hkN]
    _ = (N : ℝ) := (nat_eq_unknownMinExpectedSpread_mul hk hkN).symm

/-! ### Lower-bound and boundary checks (Section 3, line 474) -/

/-- Because $k \ge 2$ and $s \ge k - 1$, $s \cdot \frac{2}{k - 1} - 1 \ge 1$, so the lowest
estimate for the number of tanks is $s + 1$ (`GTPv10.tex:474`). -/
theorem add_one_le_unknownMinEstimate {s k : ℝ} (hk : 1 < k) (hks : k - 1 ≤ s) :
    s + 1 ≤ unknownMinEstimate s k := by
  have hk_sub_pos : 0 < k - 1 := sub_pos.mpr hk
  rw [unknownMinEstimate_def]
  have h1 : 1 ≤ s / (k - 1) := (one_le_div hk_sub_pos).mpr hks
  have hmul : s * (1 + 2 / (k - 1)) = s + 2 * (s / (k - 1)) := by ring
  linarith

/-- Two observations ($k = 2$): $\widehat{N}(s, 2) = 3s - 1$. -/
theorem unknownMinEstimate_two (s : ℝ) :
    unknownMinEstimate s 2 = 3 * s - 1 := by
  rw [unknownMinEstimate_def]
  ring

/-- Complete census ($k = N$, forcing $s = N - 1$): $\widehat{N}(N - 1, N) = N$ for $N \ne 1$. -/
theorem unknownMinEstimate_census {N : ℝ} (hN : N ≠ 1) :
    unknownMinEstimate (N - 1) N = N := by
  have hsub : N - 1 ≠ 0 := sub_ne_zero.mpr hN
  rw [unknownMinEstimate_def]
  field_simp [hsub]
  ring

/-- Non-degenerate shifted-interval witness (`N₁ = 101, N₂ = 104, k = 2`, $N = 4$): verifies
$\Pr(S = 2) = 1/3$, $\mathbb{E}[S] = 5/3$, and unbiasedness on a non-unit starting serial number. -/
theorem unknownMin_shifted_witness :
    unknownMinSpreadPMF 101 104 2 2 = (1 / 3 : ℝ) ∧
      unknownMinExpectedSpread 101 104 2 = (5 / 3 : ℝ) ∧
      unknownMinEstimate (5 / 3 : ℝ) 2 = 4 := by
  have hpmf : unknownMinSpreadPMF 101 104 2 2 = (1 / 3 : ℝ) := by
    rw [unknownMinSpreadPMF_eq_mul_div (by omega) (by omega) (by decide),
      show ((104 : ℤ) - 101 + 1).toNat = 4 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hexp : unknownMinExpectedSpread 101 104 2 = (5 / 3 : ℝ) := by
    rw [unknownMinExpectedSpread_eq (by omega) (by decide),
      show ((104 : ℤ) - 101 + 1).toNat = 4 by decide]
    norm_num
  have hest : unknownMinEstimate (5 / 3 : ℝ) 2 = 4 := by
    rw [unknownMinEstimate_two]
    norm_num
  exact ⟨hpmf, hexp, hest⟩

end Papers.arxiv_2101_08162
