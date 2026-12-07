module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2108_01642.RecurrenceDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Assembling Finite Nonrecurrent Pieces on the Integers

Finite-block nonrecurrence predicates, interval intersection density bounds, dilation and quotient
preservation of recurrence and nonrecurrence, the two-piece combining construction for $E \cup mF$,
and symmetrization to nonnegative integers via `Int.natAbs`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01642.intDilate`, `Papers.arxiv_2108_01642.intQuotientSet`:
  dilation $mS = \{mn : n \in S\}$ and quotient $S / m = \{n \in \mathbb{Z} : mn \in S\}$.
- `Papers.arxiv_2108_01642.IsFinBlockNonrecurrent`,
  `Papers.arxiv_2108_01642.IsFinBlockNonrecurrent.isIntNonrecurrent`,
  `Papers.arxiv_2108_01642.exists_translate_ncard_inter_Ico_ge`,
  `Papers.arxiv_2108_01642.eventually_exists_isFinBlockNonrecurrent`.
- `Papers.arxiv_2108_01642.IsChromaticRecurrentK.intDilate`,
  `Papers.arxiv_2108_01642.eventually_exists_isFinBlockNonrecurrent_union_intDilate`,
  `Papers.arxiv_2108_01642.eventually_isIntNonrecurrent_union_intDilate`,
  `Papers.arxiv_2108_01642.IsIntNonrecurrent.intQuotientSet`,
  `Papers.arxiv_2108_01642.natAbsImage`.

## Source correspondence

John T. Griesmer, *Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example*, `arXiv:2108.01642v4`: Section 3.1, and Section 6,
`\label{lem:QuotientNonrecurrence}`.

## Formalization Notes

In `arXiv:2108.01642v4`, Section 3.1, proof of `\label{lem:WitnessesExist}`
(`KrizInDiff_revised_denseness.tex`, lines 349--353), the statement allows arbitrary finite
$S \subseteq \mathbb{Z}$, while the proof defines $B = (A - t) \cap [m - 2k]$; when $S$ contains
negative integers (e.g. $S = \{-1\}$ with $0 \in A - t$), $0 + (-1) = -1 \notin [m]$. Intersecting
with $\{2k, \dots, m - 2k - 1\}$ removes at most $4k$ elements and restores
$B + S, B + S + S \subseteq [m]$ for all finite $S$.
-/

public section

namespace Papers.arxiv_2108_01642

open Filter Finset Function
open scoped Pointwise Topology

/-- The integer set dilation $mS = \{mn : n \in S\}$ for $m \in \mathbb{N}$. -/
def intDilate (m : ℕ) (S : Set ℤ) : Set ℤ := (fun n : ℤ ↦ (m : ℤ) * n) '' S

/-- Unfolding equation for `intDilate`. -/
lemma intDilate_def (m : ℕ) (S : Set ℤ) : intDilate m S = (fun n : ℤ ↦ (m : ℤ) * n) '' S := by rfl

/-- Membership in `intDilate m S`. -/
@[simp, grind =] lemma mem_intDilate {m : ℕ} {S : Set ℤ} {x : ℤ} :
    x ∈ intDilate m S ↔ ∃ n ∈ S, (m : ℤ) * n = x := by exact Iff.rfl

/-- Dilating the empty set yields the empty set. -/
@[simp] lemma intDilate_empty (m : ℕ) : intDilate m ∅ = ∅ := by simp [intDilate_def]

/-- Dilation preserves finiteness of subsets of $\mathbb{Z}$. -/
lemma intDilate_finite {m : ℕ} {S : Set ℤ} (hS : S.Finite) : (intDilate m S).Finite := hS.image _

/-- The integer quotient set $S / m = \{n \in \mathbb{Z} : mn \in S\}$. -/
def intQuotientSet (S : Set ℤ) (m : ℕ) : Set ℤ := {n : ℤ | (m : ℤ) * n ∈ S}

/-- Unfolding equation for `intQuotientSet`. -/
lemma intQuotientSet_def (S : Set ℤ) (m : ℕ) :
    intQuotientSet S m = {n : ℤ | (m : ℤ) * n ∈ S} := by rfl

/-- Membership in `intQuotientSet S m`. -/
@[simp, grind =] lemma mem_intQuotientSet {S : Set ℤ} {m : ℕ} {n : ℤ} :
    n ∈ intQuotientSet S m ↔ (m : ℤ) * n ∈ S := by exact Iff.rfl

/-- For $m \ge 1$, the quotient set `intQuotientSet S m` of a finite set $S$ is finite. -/
lemma intQuotientSet_finite {S : Set ℤ} {m : ℕ} (hm : 1 ≤ m) (hS : S.Finite) :
    (intQuotientSet S m).Finite :=
  hS.preimage (mul_right_injective₀ (by positivity : (m : ℤ) ≠ 0)).injOn

/-- If $m \ge 1$ and every element of $S$ is divisible by $m$, then $m(S / m) = S$. -/
lemma intDilate_intQuotientSet_eq {S : Set ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdvd : ∀ s ∈ S, (m : ℤ) ∣ s) : intDilate m (intQuotientSet S m) = S := by
  have hm0 : (m : ℤ) ≠ 0 := by positivity
  ext x; refine ⟨fun ⟨n, hn, hmn⟩ ↦ hmn ▸ hn, fun hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := hdvd x hx; have hdiv : x / (m : ℤ) = k := Int.ediv_eq_of_eq_mul_right hm0 hk
  exact ⟨x / (m : ℤ), by simp [hdiv, ← hk, hx], by simp [hdiv, ← hk]⟩

/-- A difference set $A - A$ is disjoint from $S$ if and only if $A$ is disjoint from $A + S$. -/
theorem disjoint_sub_self_iff_disjoint_add (A S : Set ℤ) :
    Disjoint (A - A) S ↔ Disjoint A (A + S) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  refine ⟨fun h x hxA hxAS ↦ ?_, fun h z hzAA hzS ↦ ?_⟩
  · obtain ⟨a, haA, s, hsS, rfl⟩ := Set.mem_add.mp hxAS
    exact h (by simpa [add_sub_cancel_left] using Set.sub_mem_sub hxA haA) hsS
  · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_sub.mp hzAA
    exact h ha₁ (by simpa [add_sub_cancel] using Set.add_mem_add ha₂ hzS)

/-- Translating $A \subseteq \mathbb{Z}$ by $-t$ leaves the difference set $A - A$ unchanged. -/
theorem sub_singleton_sub_sub_singleton (A : Set ℤ) (t : ℤ) :
    (A - {t}) - (A - {t}) = A - A := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_sub.mp hx
    obtain ⟨a₁, ha₁, y₁, hy₁, rfl⟩ := Set.mem_sub.mp hu
    obtain ⟨a₂, ha₂, y₂, hy₂, rfl⟩ := Set.mem_sub.mp hv
    rw [Set.mem_singleton_iff] at hy₁ hy₂; subst hy₁ hy₂
    simpa [sub_sub_sub_cancel_right] using Set.sub_mem_sub ha₁ ha₂
  · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_sub.mp hx
    simpa [sub_sub_sub_cancel_right] using Set.sub_mem_sub
      (Set.sub_mem_sub ha₁ (Set.mem_singleton t)) (Set.sub_mem_sub ha₂ (Set.mem_singleton t))

/-- Pointwise subtraction of a singleton distributes over set intersection. -/
theorem inter_sub_singleton (A B : Set ℤ) (t : ℤ) :
    (A ∩ B) - {t} = (A - {t}) ∩ (B - {t}) := by
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨hxA, hxB⟩ ↦ ?_⟩
  · obtain ⟨a, ⟨haA, haB⟩, y, hy, rfl⟩ := Set.mem_sub.mp hx
    exact ⟨Set.sub_mem_sub haA hy, Set.sub_mem_sub haB hy⟩
  · obtain ⟨a₁, ha₁, y₁, hy₁, heq₁⟩ := Set.mem_sub.mp hxA
    obtain ⟨a₂, ha₂, y₂, hy₂, heq₂⟩ := Set.mem_sub.mp hxB
    rw [Set.mem_singleton_iff] at hy₁ hy₂; rw [hy₁] at heq₁; rw [hy₂] at heq₂
    have ha : a₁ = a₂ := by omega
    exact heq₁ ▸ Set.sub_mem_sub ⟨ha₁, ha ▸ ha₂⟩ (Set.mem_singleton t)

private lemma add_mul_inj_of_mem_Ico {m : ℕ} {r₁ r₂ q₁ q₂ : ℤ}
    (hr₁ : r₁ ∈ Set.Ico 0 (m : ℤ)) (hr₂ : r₂ ∈ Set.Ico 0 (m : ℤ))
    (heq : r₁ + q₁ * (m : ℤ) = r₂ + q₂ * (m : ℤ)) : r₁ = r₂ ∧ q₁ = q₂ := by
  simp only [Set.mem_Ico] at hr₁ hr₂
  have hq : q₁ = q₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q₁ + 1 ≤ q₂ := hlt; nlinarith
    · have : q₂ + 1 ≤ q₁ := hgt; nlinarith
  exact ⟨by subst hq; linarith, hq⟩

private lemma injOn_add_mul_Ico {m : ℕ} (Q : Set ℤ) {R : Set ℤ} (hR : R ⊆ Set.Ico 0 (m : ℤ)) :
    Set.InjOn (fun p : ℤ × ℤ ↦ p.2 + p.1 * (m : ℤ)) (Q ×ˢ R) := by
  rintro ⟨q₁, r₁⟩ ⟨_, hr₁⟩ ⟨q₂, r₂⟩ ⟨_, hr₂⟩ heq
  obtain ⟨hr_eq, hq_eq⟩ := add_mul_inj_of_mem_Ico (hR hr₁) (hR hr₂) heq
  exact Prod.ext hq_eq hr_eq

private lemma add_ite_inj_of_disjoint {X Y : Set ℤ} {y₀ a₁ a₂ : ℤ} {q₁ q₂ : Bool}
    (hdisj : Disjoint X (X + Y)) (hy₀ : y₀ ∈ Y) (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X)
    (heq : a₁ + (if q₁ then y₀ else 0) = a₂ + (if q₂ then y₀ else 0)) :
    q₁ = q₂ ∧ a₁ = a₂ := by
  cases q₁ <;> cases q₂
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq; exact ⟨rfl, heq⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
    exact (Set.disjoint_left.mp hdisj ha₁ (heq ▸ Set.add_mem_add ha₂ hy₀)).elim
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
    exact (Set.disjoint_left.mp hdisj ha₂ (heq.symm ▸ Set.add_mem_add ha₁ hy₀)).elim
  · simp only [↓reduceIte] at heq; exact ⟨rfl, by linarith⟩

private lemma ncard_sub_singleton (B : Set ℤ) (t : ℤ) : (B - {t}).ncard = B.ncard := by
  have heq : B - ({t} : Set ℤ) = (fun x : ℤ ↦ x - t) '' B := by ext x; simp
  rw [heq, Set.ncard_image_of_injective B sub_left_injective]

private lemma ncard_Ico_int (a b : ℤ) : (Set.Ico a b).ncard = (b - a).toNat := by
  have heq : Set.Ico a b = ((Finset.Ico a b : Finset ℤ) : Set ℤ) := by ext x; simp
  rw [heq, Set.ncard_coe_finset, Int.card_Ico]

private lemma Ico_zero_add_singleton (m : ℕ) (t : ℤ) :
    Set.Ico 0 (m : ℤ) + ({t} : Set ℤ) = Set.Ico t (t + (m : ℤ)) := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [Set.mem_Ico] at hy ⊢; omega
  · simp only [Set.mem_Ico] at hx
    have hmem : x - t ∈ Set.Ico 0 (m : ℤ) := ⟨by omega, by omega⟩
    simpa [sub_add_cancel] using Set.add_mem_add hmem (Set.mem_singleton t)

private lemma zero_notMem_of_isIntNonrecurrent {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℤ}
    (hS : IsIntNonrecurrent δ S) : (0 : ℤ) ∉ S := by
  rw [isIntNonrecurrent_def] at hS
  obtain ⟨A, hA_dens, hA_disj⟩ := hS
  obtain ⟨a, ha⟩ := (infinite_of_intUpperDensity_pos (lt_of_le_of_lt hδ hA_dens)).nonempty
  exact fun h0 ↦ Set.disjoint_left.mp hA_disj (by simpa using Set.sub_mem_sub ha ha) h0

private lemma exists_min_mem_Ico {B : Set ℤ} {M : ℤ} (hB_ne : B.Nonempty)
    (hB_sub : B ⊆ Set.Ico 0 M) : ∃ bmin ∈ B, 0 ≤ bmin ∧ ∀ x ∈ B, bmin ≤ x := by
  have hB_fin : B.Finite := (Set.finite_Ico 0 M).subset hB_sub
  let bmin : ℤ := hB_fin.toFinset.min' (hB_fin.toFinset_nonempty.mpr hB_ne)
  have hbmin_mem : bmin ∈ B := hB_fin.mem_toFinset.mp (Finset.min'_mem _ _)
  exact ⟨bmin, hbmin_mem, (Set.mem_Ico.mp (hB_sub hbmin_mem)).1,
    fun x hx ↦ Finset.min'_le _ _ (hB_fin.mem_toFinset.mpr hx)⟩

private lemma le_upperNaturalDensity_of_tendsto_le {S : Set ℕ} {seq : ℕ → ℕ} {u : ℕ → ℝ} {c : ℝ}
    (hseq : Tendsto seq atTop atTop) (hu : Tendsto u atTop (nhds c))
    (hle : ∀ᶠ k : ℕ in atTop, u k ≤ (Dynamics.prefixCardIcc S (seq k) : ℝ) / (seq k : ℝ)) :
    c ≤ Dynamics.upperNaturalDensity S := by
  refine Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc hseq ?_
  rw [← hu.liminf_eq]
  exact liminf_le_liminf hle hu.isBoundedUnder_ge
    (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div_comp S seq)

private lemma block_add_subset_Ico {C S : Set ℤ} {l KF m : ℕ}
    (hC : ∀ c ∈ C, 0 ≤ c ∧ c < ((l : ℤ) - 2 * (KF : ℤ)) * (m : ℤ))
    (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ (KF : ℤ) * (m : ℤ)) :
    C ⊆ Set.Ico 0 ((l * m : ℕ) : ℤ) ∧ C + S ⊆ Set.Ico 0 ((l * m : ℕ) : ℤ) ∧
      C + S + S ⊆ Set.Ico 0 ((l * m : ℕ) : ℤ) := by
  refine ⟨fun c hc ↦ ⟨(hC c hc).1, by push_cast; nlinarith [(hC c hc).2]⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hc, s, hs, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨hc0, hcub⟩ := hC c hc; obtain ⟨hs0, hsub⟩ := hS s hs
    exact ⟨by linarith, by push_cast; nlinarith⟩
  · obtain ⟨y, hy, s₂, hs₂, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨c, hc, s₁, hs₁, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨hc0, hcub⟩ := hC c hc
    obtain ⟨hs₁0, hs₁ub⟩ := hS s₁ hs₁; obtain ⟨hs₂0, hs₂ub⟩ := hS s₂ hs₂
    exact ⟨by linarith, by push_cast; nlinarith⟩

/-- A subset $B \subseteq \{0, \dots, m - 1\}$ is a finite-block $\delta$-nonrecurrence set for
$S \subseteq \mathbb{Z}$ at scale $m$ if $|B| > \delta m$, $B \cap (B + S) = \varnothing$,
$B + S \subseteq [0, m)$, and $B + S + S \subseteq [0, m)$. -/
def IsFinBlockNonrecurrent (δ : ℝ) (S B : Set ℤ) (m : ℕ) : Prop :=
  B ⊆ Set.Ico 0 (m : ℤ) ∧ δ * (m : ℝ) < (B.ncard : ℝ) ∧ Disjoint B (B + S) ∧
    B + S ⊆ Set.Ico 0 (m : ℤ) ∧ B + S + S ⊆ Set.Ico 0 (m : ℤ)

/-- Unfolding equation for `IsFinBlockNonrecurrent`. -/
lemma isFinBlockNonrecurrent_def (δ : ℝ) (S B : Set ℤ) (m : ℕ) :
    IsFinBlockNonrecurrent δ S B m =
      (B ⊆ Set.Ico 0 (m : ℤ) ∧ δ * (m : ℝ) < (B.ncard : ℝ) ∧ Disjoint B (B + S) ∧
        B + S ⊆ Set.Ico 0 (m : ℤ) ∧ B + S + S ⊆ Set.Ico 0 (m : ℤ)) := by rfl

/-- Unfolding equivalence for `IsFinBlockNonrecurrent`. -/
@[simp, grind =]
lemma isFinBlockNonrecurrent_iff {δ : ℝ} {S B : Set ℤ} {m : ℕ} :
    IsFinBlockNonrecurrent δ S B m ↔
      B ⊆ Set.Ico 0 (m : ℤ) ∧ δ * (m : ℝ) < (B.ncard : ℝ) ∧ Disjoint B (B + S) ∧
        B + S ⊆ Set.Ico 0 (m : ℤ) ∧ B + S + S ⊆ Set.Ico 0 (m : ℤ) := by exact Iff.rfl

/-- Any `IsFinBlockNonrecurrent` configuration has strictly positive block length `0 < m`. -/
lemma IsFinBlockNonrecurrent.pos_m {δ : ℝ} {S B : Set ℤ} {m : ℕ}
    (h : IsFinBlockNonrecurrent δ S B m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hB : B = ∅ := Set.eq_empty_of_subset h.1 (by simp)
    have hlt := h.2.1; simp [hB] at hlt
  · exact hm

/-- The block $B$ in `IsFinBlockNonrecurrent δ S B m` is finite. -/
lemma IsFinBlockNonrecurrent.finite {δ : ℝ} {S B : Set ℤ} {m : ℕ}
    (h : IsFinBlockNonrecurrent δ S B m) : B.Finite := (Set.finite_Ico 0 (m : ℤ)).subset h.1

/-- Monotonicity of `IsFinBlockNonrecurrent` in the density threshold $\delta$. -/
lemma IsFinBlockNonrecurrent.mono_delta {δ δ' : ℝ} {S B : Set ℤ} {m : ℕ}
    (h : IsFinBlockNonrecurrent δ S B m) (hδ : δ' ≤ δ) : IsFinBlockNonrecurrent δ' S B m :=
  ⟨h.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg m)) h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Periodic tiling of a finite-block $\delta$-nonrecurrence configuration yields integer
$\delta$-nonrecurrence. -/
theorem IsFinBlockNonrecurrent.isIntNonrecurrent {δ : ℝ} {S B : Set ℤ} {m : ℕ}
    (h : IsFinBlockNonrecurrent δ S B m) : IsIntNonrecurrent δ S := by
  rw [isIntNonrecurrent_def]
  rcases lt_or_ge δ 0 with hδ | hδ
  · exact ⟨∅, by simpa using hδ, by simp⟩
  · have hm : 0 < m := h.pos_m
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let X : Set ℤ := {x : ℤ | ∃ j : ℕ, ∃ b ∈ B, x = b + (j : ℤ) * (m : ℤ)}
    refine ⟨X, ?_, Set.disjoint_left.mpr fun z hzXX hzS ↦ ?_⟩
    · rw [intUpperDensity_def]
      let SX : Set ℕ := {n : ℕ | (n : ℤ) ∈ X}
      refine lt_of_lt_of_le ((lt_div_iff₀ hm_real).mpr h.2.1) ?_
      let seq : ℕ → ℕ := fun K ↦ (K + 1) * m
      have hseq : Tendsto seq atTop atTop := tendsto_atTop_mono
        (fun K ↦ (Nat.le_add_right K 1).trans (Nat.le_mul_of_pos_right _ hm)) tendsto_id
      have hcard : ∀ K : ℕ, K * B.ncard ≤ Dynamics.prefixCardIcc SX (seq K) := fun K ↦ by
        rw [Dynamics.prefixCardIcc_def]
        let ψ : ℤ × ℤ → ℤ := fun p ↦ p.2 + p.1 * (m : ℤ)
        have hP_sub : ψ '' (Set.Ico 1 ((K : ℤ) + 1) ×ˢ B) ⊆
            (Nat.cast : ℕ → ℤ) '' (SX ∩ Set.Icc 1 (seq K)) := by
          rintro _ ⟨⟨j, b⟩, ⟨⟨hj1, hjK⟩, hbB⟩, rfl⟩
          have hb_I := Set.mem_Ico.mp (h.1 hbB)
          have hpos : 1 ≤ b + j * (m : ℤ) := by nlinarith
          have hub : b + j * (m : ℤ) ≤ ((seq K : ℕ) : ℤ) := by
            simp only [seq]; push_cast; nlinarith
          have hj_nat : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
          have hx_nat : (((b + j * (m : ℤ)).toNat : ℕ) : ℤ) = b + j * (m : ℤ) :=
            Int.toNat_of_nonneg (by omega)
          exact ⟨(b + j * (m : ℤ)).toNat,
            ⟨⟨j.toNat, b, hbB, by rw [hx_nat, hj_nat]⟩, by omega, by omega⟩, hx_nat⟩
        calc K * B.ncard
            = (ψ '' (Set.Ico 1 ((K : ℤ) + 1) ×ˢ B)).ncard := by
              rw [(injOn_add_mul_Ico _ h.1).ncard_image, Set.ncard_prod, ncard_Ico_int]; simp
          _ ≤ (SX ∩ Set.Icc 1 (seq K)).ncard :=
              (Set.ncard_le_ncard hP_sub (((Set.finite_Icc 1 (seq K)).subset
                Set.inter_subset_right).image _)).trans_eq
                (Set.ncard_image_of_injective _ Nat.cast_injective)
      let u : ℕ → ℝ := fun K ↦ (1 - 1 / ((K : ℝ) + 1)) * ((B.ncard : ℝ) / (m : ℝ))
      have h1 : Tendsto (fun K : ℕ ↦ (1 : ℝ) - 1 / ((K : ℝ) + 1)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hu_tend : Tendsto u atTop (nhds ((B.ncard : ℝ) / (m : ℝ))) := by
        simpa [u, one_div] using h1.mul_const ((B.ncard : ℝ) / (m : ℝ))
      refine le_upperNaturalDensity_of_tendsto_le hseq hu_tend (Eventually.of_forall fun K ↦ ?_)
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hu_eq : u K = ((K : ℝ) * (B.ncard : ℝ)) / (seq K : ℝ) := by
        simp only [u, seq]; push_cast; field_simp; ring
      exact hu_eq ▸ div_le_div_of_nonneg_right (by exact_mod_cast hcard K) (Nat.cast_nonneg _)
    · obtain ⟨x₁, ⟨j₁, b₁, hb₁, rfl⟩, x₂, ⟨j₂, b₂, hb₂, rfl⟩, rfl⟩ := Set.mem_sub.mp hzXX
      obtain ⟨hb_eq, _⟩ := add_mul_inj_of_mem_Ico (h.1 hb₁) (h.2.2.2.1 (Set.add_mem_add hb₂ hzS))
        (by ring : b₁ + (j₁ : ℤ) * (m : ℤ) =
          (b₂ + (b₁ + (j₁ : ℤ) * (m : ℤ) - (b₂ + (j₂ : ℤ) * (m : ℤ)))) + (j₂ : ℤ) * (m : ℤ))
      exact Set.disjoint_left.mp h.2.2.1 hb₁ (hb_eq ▸ Set.add_mem_add hb₂ hzS)

/-- For every $A \subseteq \mathbb{Z}$ and $m \in \mathbb{N}$, some translate $[0, m) + t$ meets $A$
in at least $\overline{d}(A) m$ elements. -/
theorem exists_translate_ncard_inter_Ico_ge (A : Set ℤ) (m : ℕ) :
    ∃ t : ℤ, intUpperDensity A * (m : ℝ) ≤ ((A ∩ (Set.Ico 0 (m : ℤ) + {t})).ncard : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by simp⟩
  · have hbound : ∀ t : ℤ, (A ∩ (Set.Ico 0 (m : ℤ) + {t})).ncard ≤ m := fun t ↦ by
      rw [Ico_zero_add_singleton]
      exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Ico _ _)).trans
        (by rw [ncard_Ico_int]; omega)
    let vals := (Finset.Icc 0 m).filter fun k ↦ ∃ t : ℤ, (A ∩ (Set.Ico 0 (m : ℤ) + {t})).ncard = k
    have h0_mem : (A ∩ (Set.Ico 0 (m : ℤ) + {0})).ncard ∈ vals :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbound 0⟩, 0, rfl⟩
    let M : ℕ := vals.max' ⟨_, h0_mem⟩
    obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals ⟨_, h0_mem⟩)).2
    have hle_M : ∀ t : ℤ, (A ∩ (Set.Ico 0 (m : ℤ) + {t})).ncard ≤ M := fun t ↦ Finset.le_max'
      vals _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbound t⟩, t, rfl⟩)
    let SA : Set ℕ := {n : ℕ | (n : ℤ) ∈ A}
    have hcover : ∀ N : ℕ, Dynamics.prefixCardIcc SA N ≤ (N / m + 1) * M := fun N ↦ by
      rw [Dynamics.prefixCardIcc_def]
      let f : ℕ → Set ℤ := fun j ↦ A ∩ (Set.Ico 0 (m : ℤ) + {1 + (j : ℤ) * (m : ℤ)})
      have hf_fin : ∀ j ∈ Finset.range (N / m + 1), (f j).Finite := fun j _ ↦
        (Set.finite_Ico (1 + (j : ℤ) * (m : ℤ)) (1 + (j : ℤ) * (m : ℤ) + (m : ℤ))).subset
          (by rw [← Ico_zero_add_singleton]; exact Set.inter_subset_right)
      have hsub : (Nat.cast : ℕ → ℤ) '' (SA ∩ Set.Icc 1 N) ⊆
          ⋃ j ∈ Finset.range (N / m + 1), f j := by
        rintro _ ⟨n, ⟨hnA, hn1, hnN⟩, rfl⟩; rw [Set.mem_iUnion₂]
        let j : ℕ := (n - 1) / m
        have hnat_Ico : 1 + j * m ≤ n ∧ n < 1 + j * m + m := by
          have := Nat.div_add_mod (n - 1) m; have := Nat.mod_lt (n - 1) hm
          have : m * j = m * ((n - 1) / m) := rfl; have := Nat.mul_comm j m; omega
        refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
          hnA, ?_⟩
        rw [Ico_zero_add_singleton, Set.mem_Ico]
        exact ⟨by exact_mod_cast hnat_Ico.1, by exact_mod_cast hnat_Ico.2⟩
      calc (SA ∩ Set.Icc 1 N).ncard
          = ((Nat.cast : ℕ → ℤ) '' (SA ∩ Set.Icc 1 N)).ncard :=
            (Set.ncard_image_of_injective _ Nat.cast_injective).symm
        _ ≤ ∑ j ∈ Finset.range (N / m + 1), (f j).ncard :=
            (Set.ncard_le_ncard hsub ((Finset.range (N / m + 1)).finite_toSet.biUnion hf_fin)).trans
              (Finset.set_ncard_biUnion_le _ f)
        _ ≤ (N / m + 1) * M := (Finset.sum_le_sum fun _ _ ↦ hle_M _).trans_eq (by simp)
    let u : ℕ → ℝ := fun N ↦ (M : ℝ) / (m : ℝ) + (M : ℝ) * (N : ℝ)⁻¹
    have hu_tend : Tendsto u atTop (nhds ((M : ℝ) / (m : ℝ))) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (M : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hle_u : ∀ᶠ N : ℕ in atTop, (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ) ≤ u N := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
      calc (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ)
          ≤ (((N / m : ℕ) : ℝ) + 1) * (M : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcover N) hN_pos.le
        _ ≤ ((N : ℝ) / (m : ℝ) + 1) * (M : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) hN_pos.le
        _ = u N := by simp only [u]; field_simp
    refine ⟨t₀, ?_⟩; rw [ht₀]; refine (le_div_iff₀ hm_pos).mp ?_
    rw [intUpperDensity_def]
    exact Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
      hu_tend.isBoundedUnder_le hu_tend.limsup_eq.le hle_u

/-- If $S \subseteq \mathbb{Z}$ is finite and $\delta$-nonrecurrent, then for all sufficiently
large $m \in \mathbb{N}$ there exists $B \subseteq [0, m)$ satisfying
`IsFinBlockNonrecurrent δ S B m`. -/
theorem eventually_exists_isFinBlockNonrecurrent {δ : ℝ} {S : Set ℤ} (hS_fin : S.Finite)
    (hS : IsIntNonrecurrent δ S) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ B : Set ℤ, IsFinBlockNonrecurrent δ S B m := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact ⟨∅, Set.empty_subset _, by simpa using mul_neg_of_neg_of_pos hδ (Nat.cast_pos.mpr hm),
      disjoint_bot_left, by simp, by simp⟩
  · rw [isIntNonrecurrent_def] at hS; obtain ⟨A, hA_dens, hA_disj⟩ := hS
    let k : ℕ := hS_fin.toFinset.sup Int.natAbs
    have hk_bound : ∀ s ∈ S, -(k : ℤ) ≤ s ∧ s ≤ (k : ℤ) := fun s hs ↦ by
      have hcast : (s.natAbs : ℤ) ≤ (k : ℤ) :=
        Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) (hS_fin.mem_toFinset.mpr hs))
      rcases Int.natAbs_eq s with h1 | h2 <;> omega
    filter_upwards [eventually_ge_atTop (4 * k + 1),
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hA_dens)).eventually
        (eventually_gt_atTop (4 * (k : ℝ)))] with m hm_4k hm_real
    obtain ⟨t, ht⟩ := exists_translate_ncard_inter_Ico_ge A m
    let B : Set ℤ := (A - {t}) ∩ Set.Ico (2 * (k : ℤ)) ((m : ℤ) - 2 * (k : ℤ))
    have htrans_card :
        ((A - {t}) ∩ Set.Ico 0 (m : ℤ)).ncard = (A ∩ (Set.Ico 0 (m : ℤ) + {t})).ncard := by
      have hIco_eq : (Set.Ico 0 (m : ℤ) + ({t} : Set ℤ)) - ({t} : Set ℤ) = Set.Ico 0 (m : ℤ) := by
        ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_sub.mp hx
          rw [Set.mem_singleton_iff] at hz; subst hz
          rw [Ico_zero_add_singleton, Set.mem_Ico] at hy; rw [Set.mem_Ico]; omega
        · simpa [add_sub_cancel_right] using Set.sub_mem_sub
            (Set.add_mem_add hx (Set.mem_singleton t)) (Set.mem_singleton t)
      rw [← ncard_sub_singleton (A ∩ (Set.Ico 0 (m : ℤ) + {t})) t, inter_sub_singleton, hIco_eq]
    have htrim : ((A - {t}) ∩ Set.Ico 0 (m : ℤ)).ncard ≤ B.ncard + 4 * k := by
      let L : Set ℤ := Set.Ico 0 (2 * (k : ℤ))
      let R : Set ℤ := Set.Ico ((m : ℤ) - 2 * (k : ℤ)) (m : ℤ)
      have hsub : (A - {t}) ∩ Set.Ico 0 (m : ℤ) ⊆ B ∪ L ∪ R := fun x ⟨hxA, hx1, hx2⟩ ↦
        if h1 : x < 2 * (k : ℤ) then Or.inl (Or.inr ⟨hx1, h1⟩)
        else if h2 : x < (m : ℤ) - 2 * (k : ℤ) then Or.inl (Or.inl ⟨hxA, by omega, h2⟩)
        else Or.inr ⟨by omega, hx2⟩
      have hB_fin : B.Finite := (Set.finite_Ico _ _).subset Set.inter_subset_right
      calc ((A - {t}) ∩ Set.Ico 0 (m : ℤ)).ncard
          ≤ B.ncard + L.ncard + R.ncard :=
            (Set.ncard_le_ncard hsub
              ((hB_fin.union (Set.finite_Ico _ _)).union (Set.finite_Ico _ _))).trans
              ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
        _ = B.ncard + 4 * k := by rw [ncard_Ico_int, ncard_Ico_int]; omega
    refine ⟨B, fun x ⟨_, hx1, hx2⟩ ↦ ⟨by omega, by omega⟩, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have : ((A ∩ (Set.Ico 0 (m : ℤ) + {t})).ncard : ℝ) ≤ (B.ncard : ℝ) + 4 * (k : ℝ) := by
        rw [← htrans_card]; exact_mod_cast htrim
      linarith
    · rw [← disjoint_sub_self_iff_disjoint_add]
      exact hA_disj.mono_left ((Set.sub_subset_sub Set.inter_subset_left
        Set.inter_subset_left).trans_eq (sub_singleton_sub_sub_singleton A t))
    · obtain ⟨b, ⟨_, hb⟩, s, hs, rfl⟩ := Set.mem_add.mp hx
      simp only [Set.mem_Ico] at hb ⊢; have := hk_bound s hs; omega
    · obtain ⟨y, hy, s₂, hs₂, rfl⟩ := Set.mem_add.mp hx
      obtain ⟨b, ⟨_, hb⟩, s₁, hs₁, rfl⟩ := Set.mem_add.mp hy
      simp only [Set.mem_Ico] at hb ⊢; have := hk_bound s₁ hs₁; have := hk_bound s₂ hs₂; omega

/-- Dilation $mS$ preserves $k$-chromatic recurrence on $\mathbb{Z}$. -/
theorem IsChromaticRecurrentK.intDilate {k : ℕ} (m : ℕ) {S : Set ℤ}
    (hS : IsChromaticRecurrentK k S) : IsChromaticRecurrentK k (intDilate m S) := by
  rw [isChromaticRecurrentK_def] at hS ⊢
  intro f
  obtain ⟨a, b, hab, hba⟩ := hS fun n : ℤ ↦ f ((m : ℤ) * n)
  exact ⟨(m : ℤ) * a, (m : ℤ) * b, hab, ⟨b - a, hba, by ring⟩⟩

/-- Given finite subsets $E, F \subseteq \{n \in \mathbb{Z} : n \ge 0\}$ that are
$\delta$-nonrecurrent and $\eta$-nonrecurrent with $\delta, \eta \in (0, 1/2)$, and
`IsFinBlockNonrecurrent δ E A m`, for all sufficiently large $l \in \mathbb{N}$ some $C \supseteq A$
satisfies `IsFinBlockNonrecurrent (2 * δ * η) (E ∪ intDilate m F) C (l * m)`. -/
theorem eventually_exists_isFinBlockNonrecurrent_union_intDilate {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {E F : Set ℤ} (hE_fin : E.Finite) (hF_fin : F.Finite)
    (hE_nn : E ⊆ {n : ℤ | 0 ≤ n}) (hF_nn : F ⊆ {n : ℤ | 0 ≤ n})
    (hE_nonrec : IsIntNonrecurrent δ E) (hF_nonrec : IsIntNonrecurrent η F)
    {A : Set ℤ} {m : ℕ} (hAm : IsFinBlockNonrecurrent δ E A m) :
    ∀ᶠ l : ℕ in Filter.atTop, ∃ C : Set ℤ,
      A ⊆ C ∧ IsFinBlockNonrecurrent (2 * δ * η) (E ∪ intDilate m F) C (l * m) := by
  have hm_pos : 0 < m := hAm.pos_m
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · filter_upwards [eventually_ge_atTop 1] with l hl
    let ψ : ℤ × ℤ → ℤ := fun p ↦ p.2 + p.1 * (m : ℤ)
    let C : Set ℤ := ψ '' (Set.Ico 0 (l : ℤ) ×ˢ A)
    refine ⟨C, fun a ha ↦ ⟨(0, a), ⟨⟨le_rfl, Nat.cast_pos.mpr hl⟩, ha⟩, by simp [ψ]⟩, ?_⟩
    rw [show E ∪ intDilate m ∅ = E by simp]
    refine ⟨?_, ?_, Set.disjoint_left.mpr fun x ⟨⟨j₁, a₁⟩, ⟨_, ha₁⟩, heq₁⟩ hxCE ↦ ?_,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨⟨j, a⟩, ⟨⟨hj0, hjl⟩, ha⟩, rfl⟩; have := Set.mem_Ico.mp (hAm.1 ha)
      exact ⟨by dsimp only [ψ]; nlinarith, by dsimp only [ψ]; push_cast; nlinarith⟩
    · rw [(injOn_add_mul_Ico _ hAm.1).ncard_image, Set.ncard_prod, ncard_Ico_int]
      simp only [sub_zero, Int.toNat_natCast]; push_cast
      have hlm_pos : (0 : ℝ) < (l : ℝ) * (m : ℝ) := mul_pos (Nat.cast_pos.mpr hl) hm_real
      have h1 : δ * ((l : ℝ) * (m : ℝ)) < (l : ℝ) * (A.ncard : ℝ) := by nlinarith [hAm.2.1]
      linarith [mul_lt_mul_of_pos_right (by nlinarith : 2 * δ * η < δ) hlm_pos]
    · obtain ⟨_, ⟨⟨j₂, a₂⟩, ⟨_, ha₂⟩, rfl⟩, e, heE, rfl⟩ := Set.mem_add.mp hxCE
      have heq : a₁ + j₁ * (m : ℤ) = (a₂ + e) + j₂ * (m : ℤ) := by
        dsimp only [ψ] at heq₁ ⊢; linarith
      obtain ⟨ha_eq, _⟩ :=
        add_mul_inj_of_mem_Ico (hAm.1 ha₁) (hAm.2.2.2.1 (Set.add_mem_add ha₂ heE)) heq
      exact Set.disjoint_left.mp hAm.2.2.1 ha₁ (ha_eq ▸ Set.add_mem_add ha₂ heE)
    · obtain ⟨_, ⟨⟨j, a⟩, ⟨⟨hj0, hjl⟩, ha⟩, rfl⟩, e, heE, rfl⟩ := Set.mem_add.mp hx
      have := Set.mem_Ico.mp (hAm.2.2.2.1 (Set.add_mem_add ha heE))
      exact ⟨by dsimp only [ψ]; nlinarith, by dsimp only [ψ]; push_cast; nlinarith⟩
    · obtain ⟨y, hy, e₂, he₂, rfl⟩ := Set.mem_add.mp hx
      obtain ⟨_, ⟨⟨j, a⟩, ⟨⟨hj0, hjl⟩, ha⟩, rfl⟩, e₁, he₁, rfl⟩ := Set.mem_add.mp hy
      have := Set.mem_Ico.mp (hAm.2.2.2.2 (Set.add_mem_add (Set.add_mem_add ha he₁) he₂))
      exact ⟨by dsimp only [ψ]; nlinarith, by dsimp only [ψ]; push_cast; nlinarith⟩
  · have hf₀_pos : 0 < f₀ := lt_of_le_of_ne (hF_nn hf₀)
      (fun h0 ↦ zero_notMem_of_isIntNonrecurrent hη0.le hF_nonrec (h0 ▸ hf₀))
    let KF : ℕ := hF_fin.toFinset.sup Int.natAbs + 1
    have hKF_pos : 0 < KF := Nat.succ_pos _
    have hF_lt_KF : ∀ f ∈ F, 0 ≤ f ∧ f < (KF : ℤ) := fun f hf ↦ by
      have hf_nn : 0 ≤ f := hF_nn hf
      have hf_eq : (f.natAbs : ℤ) = f := Int.natAbs_of_nonneg hf_nn
      have hlt : (f.natAbs : ℤ) < (KF : ℤ) := Nat.cast_lt.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (hF_fin.mem_toFinset.mpr hf)))
      exact ⟨hf_nn, by omega⟩
    let κ₁ : ℝ := (1 - 2 * δ) * η
    let κ₂ : ℝ := 2 * ((A.ncard : ℝ) - δ * (m : ℝ)) * η
    have hκ₁_pos : 0 < κ₁ := mul_pos (by linarith) hη0
    have hκ₂_pos : 0 < κ₂ := mul_pos (mul_pos zero_lt_two (sub_pos.mpr hAm.2.1)) hη0
    filter_upwards [eventually_ge_atTop (3 * KF + 1),
      (tendsto_natCast_atTop_atTop.const_mul_atTop hη0).eventually
        (eventually_gt_atTop (3 * (KF : ℝ))),
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ₁_pos).eventually
        (eventually_gt_atTop (3 * (KF : ℝ))),
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ₂_pos).eventually
        (eventually_gt_atTop (6 * (A.ncard : ℝ) * (KF : ℝ))),
      eventually_exists_isFinBlockNonrecurrent hF_fin hF_nonrec]
      with l hl_3K hl_η hl_κ₁ hl_κ₂ ⟨B₀, hB₀⟩
    let B₁ : Set ℤ := B₀ ∩ Set.Ico 0 ((l : ℤ) - 3 * (KF : ℤ))
    have hB₁_trim : B₀.ncard ≤ B₁.ncard + 3 * KF := by
      let R : Set ℤ := Set.Ico ((l : ℤ) - 3 * (KF : ℤ)) (l : ℤ)
      have hsub : B₀ ⊆ B₁ ∪ R := fun x hx ↦
        if hlt : x < (l : ℤ) - 3 * (KF : ℤ) then Or.inl ⟨hx, (Set.mem_Ico.mp (hB₀.1 hx)).1, hlt⟩
        else Or.inr ⟨by omega, (Set.mem_Ico.mp (hB₀.1 hx)).2⟩
      exact ((Set.ncard_le_ncard hsub
        ((hB₀.finite.subset Set.inter_subset_left).union (Set.finite_Ico _ _))).trans
        (Set.ncard_union_le _ _)).trans_eq (by rw [ncard_Ico_int]; omega)
    have hB₁_card_gt : η * (l : ℝ) - 3 * (KF : ℝ) < (B₁.ncard : ℝ) := by
      have : (B₀.ncard : ℝ) ≤ (B₁.ncard : ℝ) + 3 * (KF : ℝ) := by exact_mod_cast hB₁_trim
      linarith [hB₀.2.1]
    have hB₁_ne : B₁.Nonempty := by
      by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
      simp [h_emp] at hB₁_card_gt; linarith
    obtain ⟨bmin, hbmin_mem, _, hbmin_le⟩ :=
      exists_min_mem_Ico hB₁_ne (Set.inter_subset_right : B₁ ⊆ _)
    let B : Set ℤ := B₁ - {bmin}
    have h0_mem_B : (0 : ℤ) ∈ B :=
      (sub_self bmin) ▸ Set.sub_mem_sub hbmin_mem (Set.mem_singleton bmin)
    have hB_Ico : B ⊆ Set.Ico 0 ((l : ℤ) - 3 * (KF : ℤ)) := fun z hz ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.mp hz
      rw [Set.mem_singleton_iff] at hy; subst hy
      have := Set.mem_Ico.mp hx.2; have := hbmin_le x hx; exact ⟨by omega, by omega⟩
    have hB_disj : Disjoint B (B + F) := by
      rw [← disjoint_sub_self_iff_disjoint_add, sub_singleton_sub_sub_singleton]
      exact ((disjoint_sub_self_iff_disjoint_add B₀ F).mpr hB₀.2.2.1).mono_left
        (Set.sub_subset_sub Set.inter_subset_left Set.inter_subset_left)
    have hA_ne : A.Nonempty := by
      by_contra hA_emp; rw [Set.not_nonempty_iff_eq_empty] at hA_emp
      have hlt := hAm.2.1; simp [hA_emp] at hlt
      linarith [show (0 : ℝ) ≤ δ * (m : ℝ) by positivity]
    obtain ⟨a_wit, ha_wit⟩ := hA_ne
    have hS'_bound : ∀ s ∈ E ∪ intDilate m F, 0 ≤ s ∧ s ≤ (KF : ℤ) * (m : ℤ) := by
      rintro s (he | ⟨f, hf, rfl⟩)
      · have := (Set.mem_Ico.mp (hAm.1 ha_wit)).1
        have := (Set.mem_Ico.mp (hAm.2.2.2.1 (Set.add_mem_add ha_wit he))).2
        exact ⟨hE_nn he, by nlinarith⟩
      · obtain ⟨hf0, hfK⟩ := hF_lt_KF f hf; exact ⟨by positivity, by nlinarith⟩
    rcases E.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · let ψ : ℤ × ℤ → ℤ := fun p ↦ p.2 + p.1 * (m : ℤ)
      let C : Set ℤ := ψ '' (B ×ˢ Set.Ico 0 (m : ℤ))
      have hC_ub : ∀ c ∈ C, 0 ≤ c ∧ c < ((l : ℤ) - 2 * (KF : ℤ)) * (m : ℤ) := by
        rintro _ ⟨⟨b, r⟩, ⟨hb, hr⟩, rfl⟩
        have := Set.mem_Ico.mp (hB_Ico hb); have := Set.mem_Ico.mp hr
        have : b ≤ (l : ℤ) - 3 * (KF : ℤ) - 1 := by omega
        exact ⟨by dsimp only [ψ]; nlinarith, by dsimp only [ψ]; nlinarith⟩
      obtain ⟨hCI, hCS, hCSS⟩ := block_add_subset_Ico hC_ub hS'_bound
      refine ⟨C, fun a ha ↦ ⟨(0, a), ⟨h0_mem_B, hAm.1 ha⟩, by simp [ψ]⟩, hCI, ?_, ?_, hCS, hCSS⟩
      · rw [(injOn_add_mul_Ico B Set.Subset.rfl).ncard_image, Set.ncard_prod,
          ncard_sub_singleton, ncard_Ico_int]
        simp only [sub_zero, Int.toNat_natCast]; push_cast
        dsimp only [κ₁] at hl_κ₁; nlinarith [mul_lt_mul_of_pos_right hB₁_card_gt hm_real]
      · rw [Set.empty_union, Set.disjoint_left]
        intro x ⟨⟨b₁, r₁⟩, ⟨hb₁, hr₁⟩, heq₁⟩ hxCS
        obtain ⟨_, ⟨⟨b₂, r₂⟩, ⟨hb₂, hr₂⟩, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩ := Set.mem_add.mp hxCS
        have heq : r₁ + b₁ * (m : ℤ) = r₂ + (b₂ + f) * (m : ℤ) := by
          dsimp only [ψ] at heq₁ ⊢; linarith
        obtain ⟨_, hb_eq⟩ := add_mul_inj_of_mem_Ico hr₁ hr₂ heq
        exact Set.disjoint_left.mp hB_disj hb₁ (hb_eq ▸ Set.add_mem_add hb₂ hf)
    · have he₀_pos : 0 < e₀ := lt_of_le_of_ne (hE_nn he₀)
        (fun h0 ↦ zero_notMem_of_isIntNonrecurrent hδ0.le hE_nonrec (h0 ▸ he₀))
      let φ : ℤ × ℤ × Bool → ℤ := fun p ↦
        (p.1 + if p.2.2 then e₀ else 0) + (p.2.1 + if p.2.2 then f₀ else 0) * (m : ℤ)
      let P : Set (ℤ × ℤ × Bool) := A ×ˢ (B ×ˢ Set.univ)
      let C : Set ℤ := φ '' P
      have hrem_Ico : ∀ a ∈ A, ∀ q : Bool,
          (a + if q then e₀ else 0) ∈ Set.Ico 0 (m : ℤ) := fun a ha q ↦ by
        cases q
        · simpa using hAm.1 ha
        · simp only [↓reduceIte, Set.mem_Ico]
          exact ⟨by linarith [(Set.mem_Ico.mp (hAm.1 ha)).1],
            (Set.mem_Ico.mp (hAm.2.2.2.1 (Set.add_mem_add ha he₀))).2⟩
      have hφ_inj : Set.InjOn φ P := by
        rintro ⟨a₁, b₁, q₁⟩ ⟨ha₁, hb₁, _⟩ ⟨a₂, b₂, q₂⟩ ⟨ha₂, hb₂, _⟩ heq; dsimp only [φ] at heq
        obtain ⟨ha_eq, hb_eq⟩ := add_mul_inj_of_mem_Ico (hrem_Ico a₁ ha₁ q₁)
          (hrem_Ico a₂ ha₂ q₂) heq
        obtain ⟨rfl, rfl⟩ := add_ite_inj_of_disjoint hAm.2.2.1 he₀ ha₁ ha₂ ha_eq
        exact Prod.ext rfl (Prod.ext (by linarith) rfl)
      have hC_card : C.ncard = 2 * A.ncard * B₁.ncard := by
        have huniv : (Set.univ : Set Bool).ncard = 2 := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
        rw [hφ_inj.ncard_image, Set.ncard_prod, Set.ncard_prod, ncard_sub_singleton, huniv]; ring
      have hC_ub : ∀ c ∈ C, 0 ≤ c ∧ c < ((l : ℤ) - 2 * (KF : ℤ)) * (m : ℤ) := by
        rintro _ ⟨⟨a, b, q⟩, ⟨ha, hb, _⟩, rfl⟩; dsimp only [φ]
        have hr := Set.mem_Ico.mp (hrem_Ico a ha q); have hb_I := Set.mem_Ico.mp (hB_Ico hb)
        have hqf : 0 ≤ (if q then f₀ else 0) ∧ (if q then f₀ else 0) < (KF : ℤ) := by
          cases q
          · exact ⟨le_rfl, Nat.cast_pos.mpr hKF_pos⟩
          · simp only [↓reduceIte]; exact ⟨hf₀_pos.le, (hF_lt_KF f₀ hf₀).2⟩
        have : b + (if q then f₀ else 0) ≤ (l : ℤ) - 2 * (KF : ℤ) - 1 := by linarith
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨hCI, hCS, hCSS⟩ := block_add_subset_Ico hC_ub hS'_bound
      refine ⟨C, fun a ha ↦ ⟨(a, 0, false), ⟨ha, h0_mem_B, trivial⟩, by simp [φ]⟩,
        hCI, ?_, Set.disjoint_left.mpr fun x ⟨⟨a₁, b₁, q₁⟩, ⟨ha₁, hb₁, _⟩, heq₁⟩ hxCS ↦ ?_,
        hCS, hCSS⟩
      · rw [hC_card]; push_cast
        have hA_pos : (0 : ℝ) < 2 * (A.ncard : ℝ) := by
          linarith [hAm.2.1, show (0 : ℝ) < δ * (m : ℝ) by positivity]
        dsimp only [κ₂] at hl_κ₂; nlinarith [mul_lt_mul_of_pos_left hB₁_card_gt hA_pos]
      · obtain ⟨_, ⟨⟨a₂, b₂, q₂⟩, ⟨ha₂, hb₂, _⟩, rfl⟩, s, hs, rfl⟩ := Set.mem_add.mp hxCS
        rcases hs with he | ⟨f, hf, rfl⟩
        · have hr₂_Ico : (a₂ + (if q₂ then e₀ else 0) + s) ∈ Set.Ico 0 (m : ℤ) := by
            cases q₂
            · simpa using hAm.2.2.2.1 (Set.add_mem_add ha₂ he)
            · simpa using hAm.2.2.2.2 (Set.add_mem_add (Set.add_mem_add ha₂ he₀) he)
          have heq : (a₁ + if q₁ then e₀ else 0) + (b₁ + if q₁ then f₀ else 0) * (m : ℤ) =
              (a₂ + (if q₂ then e₀ else 0) + s) + (b₂ + if q₂ then f₀ else 0) * (m : ℤ) := by
            dsimp only [φ] at heq₁ ⊢; linarith
          obtain ⟨ha_eq, hb_eq⟩ := add_mul_inj_of_mem_Ico (hrem_Ico a₁ ha₁ q₁) hr₂_Ico heq
          obtain ⟨hq_eq, _⟩ := add_ite_inj_of_disjoint hB_disj hf₀ hb₁ hb₂ hb_eq
          subst hq_eq; have ha_eq' : a₁ = a₂ + s := by linarith
          exact Set.disjoint_left.mp hAm.2.2.1 ha₁ (ha_eq' ▸ Set.add_mem_add ha₂ he)
        · have heq : (a₁ + if q₁ then e₀ else 0) + (b₁ + if q₁ then f₀ else 0) * (m : ℤ) =
              (a₂ + if q₂ then e₀ else 0) + (b₂ + (if q₂ then f₀ else 0) + f) * (m : ℤ) := by
            dsimp only [φ] at heq₁ ⊢; linarith
          obtain ⟨ha_eq, hb_eq⟩ :=
            add_mul_inj_of_mem_Ico (hrem_Ico a₁ ha₁ q₁) (hrem_Ico a₂ ha₂ q₂) heq
          obtain ⟨hq_eq, _⟩ := add_ite_inj_of_disjoint hAm.2.2.1 he₀ ha₁ ha₂ ha_eq
          subst hq_eq; have hb_eq' : b₁ = b₂ + f := by linarith
          exact Set.disjoint_left.mp hB_disj hb₁ (hb_eq' ▸ Set.add_mem_add hb₂ hf)

/-- For finite sets $E, F \subseteq \{n \in \mathbb{Z} : n \ge 0\}$ that are $\delta$-nonrecurrent
and $\eta$-nonrecurrent with $\delta, \eta \in (0, 1/2)$, the combined set $E \cup mF$ is
$(2\delta\eta)$-nonrecurrent for all sufficiently large $m \in \mathbb{N}$. -/
theorem eventually_isIntNonrecurrent_union_intDilate {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {E F : Set ℤ} (hE_fin : E.Finite) (hF_fin : F.Finite)
    (hE_nn : E ⊆ {n : ℤ | 0 ≤ n}) (hF_nn : F ⊆ {n : ℤ | 0 ≤ n})
    (hE_nonrec : IsIntNonrecurrent δ E) (hF_nonrec : IsIntNonrecurrent η F) :
    ∀ᶠ m : ℕ in Filter.atTop, IsIntNonrecurrent (2 * δ * η) (E ∪ intDilate m F) := by
  filter_upwards [eventually_exists_isFinBlockNonrecurrent hE_fin hE_nonrec] with m ⟨A, hAm⟩
  obtain ⟨l, C, _, hC⟩ := (eventually_exists_isFinBlockNonrecurrent_union_intDilate
    hδ0 hδ1 hη0 hη1 hE_fin hF_fin hE_nn hF_nn hE_nonrec hF_nonrec hAm).exists
  exact hC.isIntNonrecurrent

/-- For every $m \in \mathbb{N}$, if $S \subseteq \mathbb{Z}$ is $\delta$-nonrecurrent then so is
the quotient set $S / m = \{n \in \mathbb{Z} : mn \in S\}$. -/
theorem IsIntNonrecurrent.intQuotientSet (m : ℕ) {δ : ℝ} {S : Set ℤ}
    (hS : IsIntNonrecurrent δ S) :
    IsIntNonrecurrent δ (Papers.arxiv_2108_01642.intQuotientSet S m) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · rw [isIntNonrecurrent_def]; exact ⟨∅, by simpa using hδ, by simp⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : (0 : ℤ) ∉ S := zero_notMem_of_isIntNonrecurrent hδ hS
      have hq : Papers.arxiv_2108_01642.intQuotientSet S 0 = ∅ := by ext n; simp [h0]
      rw [isIntNonrecurrent_def] at hS ⊢; obtain ⟨A, hA_dens, _⟩ := hS
      have hδ_lt_one : δ < 1 := lt_of_lt_of_le hA_dens (intUpperDensity_le_one A)
      exact ⟨Set.univ, by simpa using hδ_lt_one, by simp [hq]⟩
    · rw [isIntNonrecurrent_def] at hS ⊢; obtain ⟨A, hA_dens, hA_disj⟩ := hS
      let Ar : ℕ → Set ℤ := fun r ↦ {x ∈ A | x % (m : ℤ) = (r : ℤ)}
      have hA_eq : A = ⋃ r ∈ Finset.range m, Ar r := by
        ext x; simp only [Ar, Set.mem_iUnion, Finset.mem_range, Set.mem_sep_iff]
        refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
        have hmod_nn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by positivity)
        have hmod_lt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x (by positivity)
        exact ⟨(x % (m : ℤ)).toNat, by omega, hx, (Int.toNat_of_nonneg hmod_nn).symm⟩
      have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hex_r : ∃ r ∈ Finset.range m, δ / (m : ℝ) < intUpperDensity (Ar r) := by
        by_contra! hle
        have hsum : intUpperDensity A ≤ ∑ r ∈ Finset.range m, intUpperDensity (Ar r) :=
          hA_eq ▸ intUpperDensity_biUnion_le (Finset.range m) Ar
        have hsum_le : ∑ r ∈ Finset.range m, intUpperDensity (Ar r) ≤ δ :=
          (Finset.sum_le_sum hle).trans_eq (by simp [mul_div_cancel₀ δ hm_real.ne'])
        linarith
      obtain ⟨r, _, hr_dens⟩ := hex_r
      let A' : Set ℤ := {q : ℤ | (r : ℤ) + (m : ℤ) * q ∈ A}
      refine ⟨A', ?_, Set.disjoint_left.mpr fun x hxA' hxQ ↦ ?_⟩
      · rw [intUpperDensity_def] at hr_dens ⊢
        let SAr : Set ℕ := {n : ℕ | (n : ℤ) ∈ Ar r}
        let SA' : Set ℕ := {q : ℕ | (q : ℤ) ∈ A'}
        have hcard_le : ∀ N : ℕ,
            Dynamics.prefixCardIcc SAr N ≤ Dynamics.prefixCardIcc SA' (N / m) + 1 := fun N ↦ by
          rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
          let ψ : ℕ → ℕ := fun q ↦ r + m * q
          have hsub : SAr ∩ Set.Icc 1 N ⊆ {r} ∪ ψ '' (SA' ∩ Set.Icc 1 (N / m)) := by
            intro n ⟨⟨hnA, hn_mod⟩, _, hnN⟩
            have hn_mod_nat : n % m = r := Nat.cast_inj.mp (by rw [Int.natCast_mod, hn_mod])
            have hn_eq : n = r + m * (n / m) := by have := Nat.div_add_mod n m; omega
            rcases Nat.eq_zero_or_pos (n / m) with hq0 | hq_pos
            · rw [hq0, Nat.mul_zero, Nat.add_zero] at hn_eq
              exact Or.inl (Set.mem_singleton_iff.mpr hn_eq)
            · refine Or.inr ⟨n / m, ⟨?_, hq_pos, Nat.div_le_div_right hnN⟩, hn_eq.symm⟩
              change (r : ℤ) + (m : ℤ) * ((n / m : ℕ) : ℤ) ∈ A
              have hcast : (r : ℤ) + (m : ℤ) * ((n / m : ℕ) : ℤ) = (n : ℤ) := by
                exact_mod_cast hn_eq.symm
              exact hcast ▸ hnA
          have hψ_inj : Function.Injective ψ := fun q₁ q₂ heq ↦
            Nat.eq_of_mul_eq_mul_left hm (by dsimp only [ψ] at heq; omega)
          exact ((Set.ncard_le_ncard hsub ((Set.finite_singleton r).union
            (((Set.finite_Icc 1 (N / m)).subset Set.inter_subset_right).image ψ))).trans
            (Set.ncard_union_le _ _)).trans_eq
            (by rw [Set.ncard_singleton, Set.ncard_image_of_injective _ hψ_inj, add_comm])
        obtain ⟨seq, hseq_mono, _, hseq_tend⟩ :=
          Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc SAr
        have hseq_atTop : Tendsto seq atTop atTop := hseq_mono.tendsto_atTop
        let seq' : ℕ → ℕ := fun k ↦ seq k / m
        have hseq'_atTop : Tendsto seq' atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
          let ⟨K₀, hK₀⟩ := tendsto_atTop_atTop.mp hseq_atTop (B * m)
          ⟨K₀, fun k hk ↦ (Nat.le_div_iff_mul_le hm).mpr (hK₀ k hk)⟩
        let u : ℕ → ℝ := fun k ↦
          (m : ℝ) * ((Dynamics.prefixCardIcc SAr (seq k) : ℝ) / (seq k : ℝ)) - (seq' k : ℝ)⁻¹
        have hu_tend : Tendsto u atTop (nhds ((m : ℝ) * Dynamics.upperNaturalDensity SAr)) := by
          simpa using (hseq_tend.const_mul (m : ℝ)).sub
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hseq'_atTop))
        have hδ_lt : δ < (m : ℝ) * Dynamics.upperNaturalDensity SAr := by
          linarith [(div_lt_iff₀ hm_real).mp hr_dens]
        refine lt_of_lt_of_le hδ_lt (le_upperNaturalDensity_of_tendsto_le hseq'_atTop hu_tend ?_)
        filter_upwards [hseq_atTop.eventually (eventually_ge_atTop m)] with k hk
        have hseq'_real : (0 : ℝ) < (seq' k : ℝ) :=
          Nat.cast_pos.mpr ((Nat.le_div_iff_mul_le hm).mpr (by simpa using hk))
        have hmul_le : (m : ℝ) * (seq' k : ℝ) ≤ (seq k : ℝ) := by
          exact_mod_cast Nat.mul_div_le (seq k) m
        have h1 : (Dynamics.prefixCardIcc SAr (seq k) : ℝ) / (seq k : ℝ) ≤
            ((Dynamics.prefixCardIcc SA' (seq' k) : ℝ) + 1) / ((m : ℝ) * (seq' k : ℝ)) :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le (seq k))
            (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_le)
        have hm0 : (m : ℝ) ≠ 0 := hm_real.ne'; have hs0 : (seq' k : ℝ) ≠ 0 := hseq'_real.ne'
        have hrhs : (m : ℝ) * (((Dynamics.prefixCardIcc SA' (seq' k) : ℝ) + 1) /
            ((m : ℝ) * (seq' k : ℝ))) =
            (Dynamics.prefixCardIcc SA' (seq' k) : ℝ) / (seq' k : ℝ) + (seq' k : ℝ)⁻¹ := by
          field_simp
        dsimp only [u]; linarith [mul_le_mul_of_nonneg_left h1 hm_real.le]
      · obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Set.mem_sub.mp hxA'
        exact Set.disjoint_left.mp hA_disj
          ((by ring : ((r : ℤ) + (m : ℤ) * q₁) - ((r : ℤ) + (m : ℤ) * q₂) =
            (m : ℤ) * (q₁ - q₂)) ▸ Set.sub_mem_sub hq₁ hq₂) hxQ

/-- Image of $S \subseteq \mathbb{Z}$ under $s \mapsto |s| \in \mathbb{Z}$. -/
def natAbsImage (S : Set ℤ) : Set ℤ := (fun s : ℤ ↦ (s.natAbs : ℤ)) '' S

/-- Unfolding equation for `natAbsImage`. -/
lemma natAbsImage_def (S : Set ℤ) : natAbsImage S = (fun s : ℤ ↦ (s.natAbs : ℤ)) '' S := by rfl

/-- Membership in `natAbsImage S`. -/
@[simp, grind =]
lemma mem_natAbsImage {S : Set ℤ} {x : ℤ} :
    x ∈ natAbsImage S ↔ ∃ s ∈ S, (s.natAbs : ℤ) = x := by exact Iff.rfl

/-- Every element of `natAbsImage S` is nonnegative. -/
lemma natAbsImage_subset_nonneg (S : Set ℤ) : natAbsImage S ⊆ {n : ℤ | 0 ≤ n} := fun _ hx ↦
  let ⟨s, _, hs⟩ := mem_natAbsImage.mp hx
  hs ▸ (Nat.cast_nonneg s.natAbs : (0 : ℤ) ≤ (s.natAbs : ℤ))

/-- `natAbsImage` preserves finiteness. -/
lemma natAbsImage_finite {S : Set ℤ} (hS : S.Finite) : (natAbsImage S).Finite := hS.image _

/-- Since $E - E$ is symmetric around $0$, $S \subseteq E - E$ implies `natAbsImage S ⊆ E - E`. -/
lemma natAbsImage_subset_sub {S E : Set ℤ} (hSE : S ⊆ E - E) : natAbsImage S ⊆ E - E := by
  intro x hx; obtain ⟨s, hs, rfl⟩ := mem_natAbsImage.mp hx
  obtain ⟨e₁, he₁, e₂, he₂, hsub⟩ := Set.mem_sub.mp (hSE hs)
  rcases Int.natAbs_eq s with hpos | hneg
  · exact (by omega : (s.natAbs : ℤ) = e₁ - e₂) ▸ Set.sub_mem_sub he₁ he₂
  · exact (by omega : (s.natAbs : ℤ) = e₂ - e₁) ▸ Set.sub_mem_sub he₂ he₁

/-- Replacing elements of $S$ by their absolute values preserves $k$-chromatic recurrence. -/
theorem IsChromaticRecurrentK.natAbsImage {k : ℕ} {S : Set ℤ}
    (hS : IsChromaticRecurrentK k S) : IsChromaticRecurrentK k (natAbsImage S) := by
  rw [isChromaticRecurrentK_def] at hS ⊢; intro f; obtain ⟨a, b, hab, hba⟩ := hS f
  rcases Int.natAbs_eq (b - a) with hpos | hneg
  · exact ⟨a, b, hab, mem_natAbsImage.mpr ⟨b - a, hba, hpos.symm⟩⟩
  · exact ⟨b, a, hab.symm, mem_natAbsImage.mpr ⟨b - a, hba, by omega⟩⟩

/-- Replacing elements of $S$ by their absolute values preserves $\delta$-nonrecurrence. -/
theorem IsIntNonrecurrent.natAbsImage {δ : ℝ} {S : Set ℤ}
    (hS : IsIntNonrecurrent δ S) : IsIntNonrecurrent δ (natAbsImage S) := by
  rw [isIntNonrecurrent_def] at hS ⊢; obtain ⟨A, hA_dens, hA_disj⟩ := hS
  refine ⟨A, hA_dens, Set.disjoint_left.mpr fun x hzAA hx ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_natAbsImage.mp hx
  obtain ⟨a₁, ha₁, a₂, ha₂, hsub⟩ := Set.mem_sub.mp hzAA
  rcases Int.natAbs_eq s with hpos | hneg
  · exact Set.disjoint_left.mp hA_disj ((by omega : s = a₁ - a₂) ▸ Set.sub_mem_sub ha₁ ha₂) hs
  · exact Set.disjoint_left.mp hA_disj ((by omega : s = a₂ - a₁) ▸ Set.sub_mem_sub ha₂ ha₁) hs

/-- `natAbsImage` commutes with `intDilate`. -/
lemma natAbsImage_intDilate (m : ℕ) (S : Set ℤ) :
    natAbsImage (intDilate m S) = intDilate m (natAbsImage S) := by
  ext x; simp only [mem_natAbsImage, mem_intDilate]; constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨(n.natAbs : ℤ), ⟨n, hn, rfl⟩, by rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨(m : ℤ) * n, ⟨n, hn, rfl⟩, by rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]⟩

end Papers.arxiv_2108_01642
