module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantinidis, Aditya
   Ramamoorthy, "Aspis: Robust Detection for Distributed Learning", arXiv:2108.02416 (v3),
   https://arxiv.org/abs/2108.02416. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02416.DetectionGraph

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Data.Finset.Powerset

/-!
# Aspis Disagreement-Set Combinatorics and Fixed-Disagreement Attack

This module formalizes the disagreement-set optimization problem, Vandermonde–symmetry identity,
and fixed-disagreement-set attack construction of Aspis (`arXiv:2108.02416v3`, Section 4.2,
Theorem 1 achievability, Appendix A.2, and Figure 2(b)):

1. **Vandermonde + symmetry identity**: For all $q \in \mathbb{N}$ and odd $r = 2r' - 1$,
   $$2 \sum_{j = r'}^{r} \binom{q}{j} \binom{q}{r - j} = \binom{2q}{r}.$$
2. **Disagreement-set optimization (Eqs. (6)–(7) and Appendix A.2)**: For any disagreement sets
   $\{D_i\}_{i \in A}$ with $|D_i| \le q$ and $|A| \le q$, the union $\bigcup_{j = r'}^{r} X_j(D)$
   of files with $j$ active adversaries whose remaining workers lie in $\bigcap_{i \in A'} D_i$
   has cardinality at most $\frac{1}{2} \binom{2q}{r}$, with exact equality whenever $K \ge 2q$ by
   fixing $D_i = D_0 \subseteq \mathcal{U} \setminus A$ of cardinality $q$.
3. **Fixed-disagreement-set attack (`fixedDisagreementAttack`)**: When $q < K / 2$, $r \ge 3$ is
   odd, $r' \le q$, and $d \ge 1$, fixing $D \subset H$ of size $q$ and distorting every file
   $S \subseteq A \cup D$ with $|S \cap A| \ge r'$ creates two distinct maximum cliques $H$ and
   $A \cup (H \setminus D)$ of size $K - q$ in `detectionGraph` (triggering detection failure
   and Case 2 majority voting) and corrupts $\frac{1}{2} \binom{2q}{r}$ files.
4. **Concrete Figure 2(b) witness**: Full verification on $(K, q, r) = (7, 3, 3)$ with
   $A = \{0, 1, 2\}$, $D = \{3, 4, 5\}$, $H \setminus D = \{6\}$, two maximum cliques
   $\{0, 1, 2, 6\}$ and $\{3, 4, 5, 6\}$ of size $4$, and $c^{(3)} = 10 = \frac{1}{2}\binom{6}{3}$.

## Main declarations

- `Papers.arxiv_2108_02416.two_mul_sum_Icc_choose_mul_choose`,
  `Papers.arxiv_2108_02416.sum_Icc_choose_mul_choose_eq_half`: Vandermonde–symmetry identity.
- `Papers.arxiv_2108_02416.activeAdvFiles`,
  `Papers.arxiv_2108_02416.corruptedFilesOfDisagreement`,
  `Papers.arxiv_2108_02416.card_activeAdvFiles_le`,
  `Papers.arxiv_2108_02416.card_corruptedFilesOfDisagreement_le`,
  `Papers.arxiv_2108_02416.card_corruptedFilesOfDisagreement_const`,
  `Papers.arxiv_2108_02416.optimal_disagreement_max`: disagreement-set optimization (Eq. (7)).
- `Papers.arxiv_2108_02416.fixedDisagreementAttack`,
  `Papers.arxiv_2108_02416.fixedDisagreementAttack_two_maxCliques`,
  `Papers.arxiv_2108_02416.case2CorruptedFiles`,
  `Papers.arxiv_2108_02416.fixedDisagreementAttack_card_corrupted`: fixed-disagreement
  attack achieving $\frac{1}{2} \binom{2q}{r}$ corrupted files.
- `Papers.arxiv_2108_02416.optimalAttack_witness_K7_q3_r3`: Figure 2(b) witness.

## Source correspondence

From `mlsys_2022.tex` (`arXiv:2108.02416v3`):

- Section 4.2 (Eqs. (6)–(7)):
  `activeAdvFiles`, `corruptedFilesOfDisagreement`, `optimal_disagreement_max`.
- Theorem 1 (second sentence, achievability) and Appendix A.2:
  `two_mul_sum_Icc_choose_mul_choose`, `card_activeAdvFiles_le`,
  `card_corruptedFilesOfDisagreement_le`, `card_corruptedFilesOfDisagreement_const`,
  `fixedDisagreementAttack`, `fixedDisagreementAttack_two_maxCliques`, `case2CorruptedFiles`,
  `fixedDisagreementAttack_card_corrupted`.
- Figure 2(b): `optimalAttack_witness_K7_q3_r3`.

## Formalization Notes

See `Papers.arxiv_2108_02416.OptimalityAnalysis` and `README.md#formalization-notes` regarding the
optimality bound in Theorem 1 when Case 1 unique-clique attacks or unrestricted-degree Case 2
attacks are permitted.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2108_02416

/-! ### Vandermonde and symmetry identity (Appendix A.2) -/

/-- Exact natural-number Vandermonde–symmetry identity for odd `r`:
`2 * ∑ j ∈ Finset.Icc ((r + 1) / 2) r, q.choose j * q.choose (r - j) = (2 * q).choose r`. -/
theorem two_mul_sum_Icc_choose_mul_choose (q r : ℕ) (hr : Odd r) :
    2 * ∑ j ∈ Finset.Icc ((r + 1) / 2) r, q.choose j * q.choose (r - j) =
      (2 * q).choose r := by
  obtain ⟨m, rfl⟩ := hr
  have hr1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hr1]
  have hvand : (2 * q).choose (2 * m + 1) =
      ∑ j ∈ Finset.range (2 * m + 2), q.choose j * q.choose (2 * m + 1 - j) := by
    rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : ∑ j ∈ Finset.range (2 * m + 2), q.choose j * q.choose (2 * m + 1 - j) =
      (∑ j ∈ Finset.range (m + 1), q.choose j * q.choose (2 * m + 1 - j)) +
        ∑ k ∈ Finset.range (m + 1),
          q.choose (m + 1 + k) * q.choose (2 * m + 1 - (m + 1 + k)) := by
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have hrefl : ∑ j ∈ Finset.range (m + 1), q.choose j * q.choose (2 * m + 1 - j) =
      ∑ k ∈ Finset.range (m + 1),
        q.choose (m + 1 + k) * q.choose (2 * m + 1 - (m + 1 + k)) := by
    rw [← Finset.sum_range_reflect (fun j ↦ q.choose j * q.choose (2 * m + 1 - j)) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have h1 : m + 1 - 1 - k = m - k := by omega
    have h2 : 2 * m + 1 - (m - k) = m + 1 + k := by omega
    have h3 : 2 * m + 1 - (m + 1 + k) = m - k := by omega
    rw [h1, h2, h3, mul_comm]
  have hicc : ∑ k ∈ Finset.range (m + 1),
        q.choose (m + 1 + k) * q.choose (2 * m + 1 - (m + 1 + k)) =
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), q.choose j * q.choose (2 * m + 1 - j) := by
    refine Finset.sum_nbij' (fun k ↦ m + 1 + k) (fun j ↦ j - (m + 1)) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro k _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro _ _
      rfl
  omega

/-- Rational identity `∑ j ∈ Finset.Icc ((r + 1) / 2) r, q.choose j * q.choose (r - j) =
(2 * q).choose r / 2` for odd `r`. -/
theorem sum_Icc_choose_mul_choose_eq_half (q r : ℕ) (hr : Odd r) :
    ∑ j ∈ Finset.Icc ((r + 1) / 2) r, (q.choose j : ℚ) * (q.choose (r - j) : ℚ) =
      ((2 * q).choose r : ℚ) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_sum_Icc_choose_mul_choose q r hr)
  push_cast at h
  linarith

/-! ### Disagreement-set optimization problem (Section 4.2, Eqs. (6)–(7)) -/

/-- Set `X_j` of `r`-element files containing an active adversary subset `A' ⊆ A ∩ S` of size `j`
such that every remaining worker `v ∈ S \ A'` belongs to `⋂ i ∈ A', D i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def activeAdvFiles (K r : ℕ) (A : Finset (Fin K))
    (D : Fin K → Finset (Fin K)) (j : ℕ) : Finset (Finset (Fin K)) := by
  classical
  exact (fileSubsets K r).filter fun S ↦
    ∃ A' ⊆ A ∩ S, A'.card = j ∧ ∀ v ∈ S \ A', ∀ i ∈ A', v ∈ D i

@[grind =]
theorem mem_activeAdvFiles_iff {K r : ℕ} {A : Finset (Fin K)}
    {D : Fin K → Finset (Fin K)} {j : ℕ} {S : Finset (Fin K)} :
    S ∈ activeAdvFiles K r A D j ↔
      S.card = r ∧ ∃ A' ⊆ A ∩ S, A'.card = j ∧ ∀ v ∈ S \ A', ∀ i ∈ A', v ∈ D i := by
  classical
  simp [activeAdvFiles]

/-- Union `⋃ j ∈ Icc ((r + 1) / 2) r, X_j` of corrupted files determined by disagreement sets
`D : Fin K → Finset (Fin K)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def corruptedFilesOfDisagreement (K r : ℕ) (A : Finset (Fin K))
    (D : Fin K → Finset (Fin K)) : Finset (Finset (Fin K)) :=
  (Finset.Icc ((r + 1) / 2) r).biUnion fun j ↦ activeAdvFiles K r A D j

/-- Definitional unfolding of `corruptedFilesOfDisagreement`. -/
theorem corruptedFilesOfDisagreement_def (K r : ℕ) (A : Finset (Fin K))
    (D : Fin K → Finset (Fin K)) :
    corruptedFilesOfDisagreement K r A D =
      (Finset.Icc ((r + 1) / 2) r).biUnion fun j ↦ activeAdvFiles K r A D j :=
  rfl

/-- Upper bound `|X_j| ≤ q.choose j * q.choose (r - j)` whenever `A.card ≤ q`, `1 ≤ j`, and
`(D i).card ≤ q` for all `i ∈ A`. -/
theorem card_activeAdvFiles_le {K r : ℕ} (A : Finset (Fin K))
    (D : Fin K → Finset (Fin K)) {q j : ℕ} (hA : A.card ≤ q) (hj : 1 ≤ j)
    (hD : ∀ i ∈ A, (D i).card ≤ q) :
    (activeAdvFiles K r A D j).card ≤ q.choose j * q.choose (r - j) := by
  classical
  by_cases hjr : j ≤ r
  · let fiber : Finset (Fin K) → Finset (Finset (Fin K)) := fun A' ↦
      (fileSubsets K r).filter fun S ↦ A' ⊆ S ∧ ∀ v ∈ S \ A', ∀ i ∈ A', v ∈ D i
    have hsub : activeAdvFiles K r A D j ⊆ (A.powersetCard j).biUnion fiber := by
      intro S hS
      rw [mem_activeAdvFiles_iff] at hS
      obtain ⟨hSr, A', hA'sub, hA'card, hmemD⟩ := hS
      rw [Finset.mem_biUnion]
      refine ⟨A', Finset.mem_powersetCard.mpr ⟨hA'sub.trans Finset.inter_subset_left, hA'card⟩, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨mem_fileSubsets_iff.mpr hSr, hA'sub.trans Finset.inter_subset_right, hmemD⟩
    have hle1 : (activeAdvFiles K r A D j).card ≤
        ∑ A' ∈ A.powersetCard j, (fiber A').card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∀ A' ∈ A.powersetCard j, (fiber A').card ≤ q.choose (r - j) := by
      intro A' hA'
      rw [Finset.mem_powersetCard] at hA'
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hA'.2.symm ▸ hj)
      let C : Finset (Fin K) := Finset.univ.filter fun v ↦ ∀ i ∈ A', v ∈ D i
      have hCsub : C ⊆ D i₀ := fun v hv ↦ (Finset.mem_filter.mp hv).2 i₀ hi₀
      have hCcard : C.card ≤ q := (Finset.card_le_card hCsub).trans (hD i₀ (hA'.1 hi₀))
      have hinj : (fiber A').card ≤ ((C \ A').powersetCard (r - j)).card := by
        refine Finset.card_le_card_of_injOn (fun S ↦ S \ A') ?_ ?_
        · intro S hS
          rw [Finset.mem_coe] at hS
          dsimp only [fiber] at hS
          rw [Finset.mem_filter, mem_fileSubsets_iff] at hS
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨fun v hv ↦ ?_, ?_⟩
          · rw [Finset.mem_sdiff] at hv ⊢
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hS.2.2 v (Finset.mem_sdiff.mpr hv)⟩,
              hv.2⟩
          · rw [Finset.card_sdiff_of_subset hS.2.1, hS.1, hA'.2]
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_coe] at hS₁ hS₂
          dsimp only [fiber] at hS₁ hS₂
          rw [Finset.mem_filter] at hS₁ hS₂
          have hu1 : A' ∪ (S₁ \ A') = S₁ := Finset.union_sdiff_of_subset hS₁.2.1
          have hu2 : A' ∪ (S₂ \ A') = S₂ := Finset.union_sdiff_of_subset hS₂.2.1
          dsimp only at heq
          rw [← hu1, ← hu2, heq]
      rw [Finset.card_powersetCard] at hinj
      have hCsdiff : (C \ A').card ≤ C.card := by
        rw [Finset.card_sdiff]
        exact Nat.sub_le _ _
      exact hinj.trans (Nat.choose_le_choose (r - j) (hCsdiff.trans hCcard))
    calc
      (activeAdvFiles K r A D j).card
        ≤ ∑ A' ∈ A.powersetCard j, (fiber A').card := hle1
      _ ≤ ∑ _A' ∈ A.powersetCard j, q.choose (r - j) :=
          Finset.sum_le_sum fun A' hA' ↦ hle2 A' hA'
      _ = A.card.choose j * q.choose (r - j) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ q.choose j * q.choose (r - j) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_choose j hA)
  · have hempty : activeAdvFiles K r A D j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rw [mem_activeAdvFiles_iff] at hS
      obtain ⟨hSr, A', hA'sub, hA'card, _⟩ := hS
      have hle : j ≤ r := by
        rw [← hA'card, ← hSr]
        exact Finset.card_le_card (hA'sub.trans Finset.inter_subset_right)
      exact hjr hle
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Upper bound `2 * (corruptedFilesOfDisagreement K r A D).card ≤ (2 * q).choose r` for odd
`r`, `A.card ≤ q`, and `∀ i ∈ A, (D i).card ≤ q`. -/
theorem card_corruptedFilesOfDisagreement_le {K r : ℕ} (hr : Odd r)
    (A : Finset (Fin K)) (D : Fin K → Finset (Fin K)) {q : ℕ}
    (hA : A.card ≤ q) (hD : ∀ i ∈ A, (D i).card ≤ q) :
    2 * (corruptedFilesOfDisagreement K r A D).card ≤ (2 * q).choose r := by
  have hbi : (corruptedFilesOfDisagreement K r A D).card ≤
      ∑ j ∈ Finset.Icc ((r + 1) / 2) r, (activeAdvFiles K r A D j).card :=
    Finset.card_biUnion_le
  have hsum : ∑ j ∈ Finset.Icc ((r + 1) / 2) r, (activeAdvFiles K r A D j).card ≤
      ∑ j ∈ Finset.Icc ((r + 1) / 2) r, q.choose j * q.choose (r - j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := by
      obtain ⟨m, rfl⟩ := hr
      omega
    exact card_activeAdvFiles_le A D hA hj1 hD
  have hle := hbi.trans hsum
  have hid := two_mul_sum_Icc_choose_mul_choose q r hr
  omega

/-- Exact count when all adversaries share the same disagreement set `D₀` disjoint from `A` with
`A.card = q` and `D₀.card = q`:
`2 * (corruptedFilesOfDisagreement K r A (fun _ ↦ D₀)).card = (2 * q).choose r`. -/
theorem card_corruptedFilesOfDisagreement_const {K r : ℕ} (hr : Odd r)
    {A D₀ : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hD₀ : D₀.card = q)
    (hdisj : Disjoint A D₀) :
    2 * (corruptedFilesOfDisagreement K r A (fun _ ↦ D₀)).card = (2 * q).choose r := by
  have hr1 : 1 ≤ (r + 1) / 2 := by
    obtain ⟨m, rfl⟩ := hr
    omega
  have hchar : ∀ j ∈ Finset.Icc ((r + 1) / 2) r,
      activeAdvFiles K r A (fun _ ↦ D₀) j =
        ((A ∪ D₀).powersetCard r).filter fun S ↦ (S ∩ A).card = j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hr1.trans hj.1
    ext S
    rw [mem_activeAdvFiles_iff, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSr, A', hA'sub, hA'card, hmemD⟩
      have hA'A : A' ⊆ A := hA'sub.trans Finset.inter_subset_left
      have hA'S : A' ⊆ S := hA'sub.trans Finset.inter_subset_right
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hA'card.symm ▸ hj1)
      have hSdiff : S \ A' ⊆ D₀ := fun v hv ↦ hmemD v hv i₀ hi₀
      have hSA_eq : S ∩ A = A' := by
        ext v
        rw [Finset.mem_inter]
        refine ⟨fun ⟨hvS, hvA⟩ ↦ ?_, fun hvA' ↦ ⟨hA'S hvA', hA'A hvA'⟩⟩
        by_contra hvA'
        have hvD : v ∈ D₀ := hSdiff (Finset.mem_sdiff.mpr ⟨hvS, hvA'⟩)
        exact Finset.disjoint_left.mp hdisj hvA hvD
      have hSAD : S ⊆ A ∪ D₀ := by
        intro v hvS
        rw [Finset.mem_union]
        by_cases hvA' : v ∈ A'
        · exact Or.inl (hA'A hvA')
        · exact Or.inr (hSdiff (Finset.mem_sdiff.mpr ⟨hvS, hvA'⟩))
      exact ⟨⟨hSAD, hSr⟩, hSA_eq ▸ hA'card⟩
    · rintro ⟨⟨hSAD, hSr⟩, hSAcard⟩
      refine ⟨hSr, S ∩ A, Finset.subset_inter Finset.inter_subset_right Finset.inter_subset_left,
        hSAcard, fun v hv _ _ ↦ ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_inter] at hv
      rcases Finset.mem_union.mp (hSAD hv.1) with hvA | hvD
      · exact False.elim (hv.2 ⟨hv.1, hvA⟩)
      · exact hvD
  have hpw : (Finset.Icc ((r + 1) / 2) r : Set ℕ).PairwiseDisjoint
      (fun j ↦ activeAdvFiles K r A (fun _ ↦ D₀) j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [hchar j₁ hj₁, hchar j₂ hj₂, Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hcard_eq : (corruptedFilesOfDisagreement K r A (fun _ ↦ D₀)).card =
      ∑ j ∈ Finset.Icc ((r + 1) / 2) r, q.choose j * q.choose (r - j) := by
    rw [corruptedFilesOfDisagreement, Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hchar j hj]
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    rw [Finset.card_filter_powersetCard_card_inter (A ∪ D₀) A hjr]
    have hinter : (A ∪ D₀) ∩ A = A := by
      ext v
      simp
    have hsdiff : (A ∪ D₀) \ A = D₀ := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hvA⟩ ↦ h.resolve_left hvA,
        fun hvD ↦ ⟨Or.inr hvD, Finset.disjoint_right.mp hdisj hvD⟩⟩
    rw [hinter, hsdiff, hA, hD₀]
  rw [hcard_eq, two_mul_sum_Icc_choose_mul_choose q r hr]

/-- When `K ≥ 2 * q`, `A.card = q`, and `r` is odd, the cardinality of
`corruptedFilesOfDisagreement K r A D` over all disagreement families `D` with
`∀ i ∈ A, (D i).card ≤ q` is maximized by a constant family `fun _ ↦ D₀` (`D₀ ⊆ univ \ A`,
`D₀.card = q`) and satisfies `2 * card = (2 * q).choose r`. -/
theorem optimal_disagreement_max {K r q : ℕ} (hr : Odd r) (hK : 2 * q ≤ K)
    {A : Finset (Fin K)} (hA : A.card = q) :
    ∃ D₀ : Finset (Fin K), D₀ ⊆ Finset.univ \ A ∧ D₀.card = q ∧
      2 * (corruptedFilesOfDisagreement K r A (fun _ ↦ D₀)).card = (2 * q).choose r ∧
      ∀ D : Fin K → Finset (Fin K), (∀ i ∈ A, (D i).card ≤ q) →
        (corruptedFilesOfDisagreement K r A D).card ≤
          (corruptedFilesOfDisagreement K r A (fun _ ↦ D₀)).card := by
  have hHcard : q ≤ (Finset.univ \ A : Finset (Fin K)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA]
    omega
  obtain ⟨D₀, hD₀sub, hD₀card⟩ := Finset.exists_subset_card_eq hHcard
  have hdisj : Disjoint A D₀ :=
    Finset.disjoint_of_subset_right hD₀sub disjoint_sdiff_self_right
  have hexact := card_corruptedFilesOfDisagreement_const hr hA hD₀card hdisj
  refine ⟨D₀, hD₀sub, hD₀card, hexact, fun D hD ↦ ?_⟩
  have hle := card_corruptedFilesOfDisagreement_le hr A D hA.le hD
  omega

/-! ### Fixed-disagreement-set attack construction (Theorem 1 achievability & Figure 2(b)) -/

/-- Whenever `0 < d`, there exists a distortion function `distort` differing everywhere from
`trueGrad`. -/
theorem exists_distort_ne_of_pos {K d : ℕ} (hd : 0 < d)
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) :
    ∃ distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d),
      ∀ S : Finset (Fin K), distort S ≠ trueGrad S := by
  refine ⟨fun S ↦ trueGrad S + EuclideanSpace.single ⟨0, hd⟩ 1, fun S heq ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) heq
  simp at h0

/-- Fixed-disagreement-set attack: all adversaries `u ∈ A` return `distort S` on every file
`S ⊆ A ∪ D` with `(r + 1) / 2 ≤ (S ∩ A).card`, and return `trueGrad S` on all other files. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fixedDisagreementAttack {K r d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (A D : Finset (Fin K))
    (distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) (u : Fin K) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if u ∈ A ∧ S ⊆ A ∪ D ∧ (r + 1) / 2 ≤ (S ∩ A).card then distort S else trueGrad S

/-- `fixedDisagreementAttack` satisfies `IsHonestConsistent`. -/
theorem fixedDisagreementAttack_honestConsistent {K r d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (A D : Finset (Fin K))
    (distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) :
    IsHonestConsistent K r A trueGrad (fixedDisagreementAttack (r := r) trueGrad A D distort) := by
  classical
  intro S _ u _ huA
  simp [fixedDisagreementAttack, huA]

/-- Under `fixedDisagreementAttack`, the set `Finset.univ \ D` forms a clique in
`detectionGraph` whenever `2 ≤ r`. -/
theorem fixedDisagreementAttack_isClique_alt {K r d : ℕ} (hr2 : 2 ≤ r)
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (A D : Finset (Fin K))
    (distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) :
    (detectionGraph K r (fixedDisagreementAttack (r := r) trueGrad A D distort)).IsClique
      ((Finset.univ \ D : Finset (Fin K)) : Set (Fin K)) := by
  classical
  intro u hu v hv huv
  rw [Finset.mem_coe, Finset.mem_sdiff] at hu hv
  rw [detectionGraph_adj_iff hr2]
  refine ⟨huv, fun S hS ↦ ?_⟩
  rw [mem_commonFiles_iff] at hS
  simp only [fixedDisagreementAttack]
  by_cases hcond : S ⊆ A ∪ D ∧ (r + 1) / 2 ≤ (S ∩ A).card
  · have huA : u ∈ A := by
      rcases Finset.mem_union.mp (hcond.1 hS.2.1) with h | h
      · exact h
      · exact False.elim (hu.2 h)
    have hvA : v ∈ A := by
      rcases Finset.mem_union.mp (hcond.1 hS.2.2) with h | h
      · exact h
      · exact False.elim (hv.2 h)
    simp [huA, hvA, hcond]
  · simp [hcond]

/-- Under `fixedDisagreementAttack` with `r ≥ 3` odd, `(r + 1) / 2 ≤ q`, `A.card = q`, `D.card = q`,
`D ⊆ Finset.univ \ A`, and `∀ S, distort S ≠ trueGrad S`, there is no edge in `detectionGraph`
between any `u ∈ A` and any `w ∈ D`. -/
theorem fixedDisagreementAttack_not_adj_adv_disagreement {K r q d : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hq : (r + 1) / 2 ≤ q)
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    {A D : Finset (Fin K)} (hA : A.card = q) (hDH : D ⊆ Finset.univ \ A) (hD : D.card = q)
    {distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    (hdist : ∀ S : Finset (Fin K), distort S ≠ trueGrad S)
    {u w : Fin K} (hu : u ∈ A) (hw : w ∈ D) :
    ¬ (detectionGraph K r (fixedDisagreementAttack (r := r) trueGrad A D distort)).Adj u w := by
  classical
  have hr2 : 2 ≤ r := by omega
  have hdisj : Disjoint A D :=
    Finset.disjoint_of_subset_right hDH disjoint_sdiff_self_right
  have hwA : w ∉ A := (Finset.mem_sdiff.mp (hDH hw)).2
  have huw : u ≠ w := fun h ↦ hwA (h ▸ hu)
  rw [detectionGraph_adj_iff hr2, not_and, not_forall]
  intro _
  push Not
  set r' := (r + 1) / 2
  have hr'_ge : 2 ≤ r' := by
    obtain ⟨m, rfl⟩ := hr
    omega
  have hr'_le : r' ≤ r - 1 := by
    obtain ⟨m, rfl⟩ := hr
    omega
  have hA_sub : r' - 1 ≤ (A.erase u).card := by
    rw [Finset.card_erase_of_mem hu, hA]
    omega
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hA_sub
  have hD_sub : r - r' - 1 ≤ (D.erase w).card := by
    rw [Finset.card_erase_of_mem hw, hD]
    omega
  obtain ⟨D₀, hD₀sub, hD₀card⟩ := Finset.exists_subset_card_eq hD_sub
  let A₁ := insert u A₀
  let D₁ := insert w D₀
  let S := A₁ ∪ D₁
  have huA₀ : u ∉ A₀ := fun h ↦ (Finset.mem_erase.mp (hA₀sub h)).1 rfl
  have hwD₀ : w ∉ D₀ := fun h ↦ (Finset.mem_erase.mp (hD₀sub h)).1 rfl
  have hA₁sub : A₁ ⊆ A := Finset.insert_subset_iff.mpr ⟨hu, hA₀sub.trans (Finset.erase_subset _ _)⟩
  have hD₁sub : D₁ ⊆ D := Finset.insert_subset_iff.mpr ⟨hw, hD₀sub.trans (Finset.erase_subset _ _)⟩
  have hA₁card : A₁.card = r' := by
    rw [Finset.card_insert_of_notMem huA₀, hA₀card]
    omega
  have hD₁card : D₁.card = r - r' := by
    rw [Finset.card_insert_of_notMem hwD₀, hD₀card]
    omega
  have hdisj1 : Disjoint A₁ D₁ := hdisj.mono hA₁sub hD₁sub
  have hScard : S.card = r := by
    rw [Finset.card_union_of_disjoint hdisj1, hA₁card, hD₁card]
    omega
  have huS : u ∈ S := Finset.mem_union_left D₁ (Finset.mem_insert_self u A₀)
  have hwS : w ∈ S := Finset.mem_union_right A₁ (Finset.mem_insert_self w D₀)
  have hSAD : S ⊆ A ∪ D := Finset.union_subset_union hA₁sub hD₁sub
  have hSA : S ∩ A = A₁ := by
    ext x
    rw [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hx, hxA⟩ ↦ ?_, fun hx ↦ ⟨Or.inl hx, hA₁sub hx⟩⟩
    rcases hx with hx | hx
    · exact hx
    · exact False.elim (Finset.disjoint_left.mp hdisj hxA (hD₁sub hx))
  refine ⟨S, mem_commonFiles_iff.mpr ⟨hScard, huS, hwS⟩, ?_⟩
  have hr'_le_refl : (r + 1) / 2 ≤ r' := le_rfl
  simp only [fixedDisagreementAttack, hu, hwA, false_and, ↓reduceIte, hSAD, hSA, hA₁card,
    hr'_le_refl, and_self]
  exact hdist S

/-- Under `fixedDisagreementAttack` (with `r ≥ 3` odd, `(r + 1) / 2 ≤ q`, `A.card = q`,
`D ⊆ Finset.univ \ A`, `D.card = q`, and `∀ S, distort S ≠ trueGrad S`), `detectionGraph` has two
distinct maximum cliques `Finset.univ \ A` and `Finset.univ \ D` of size `K - q`, so
`detectHonestWorkers` returns `none`. -/
theorem fixedDisagreementAttack_two_maxCliques {K r q d : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hq : (r + 1) / 2 ≤ q)
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    {A D : Finset (Fin K)} (hA : A.card = q) (hDH : D ⊆ Finset.univ \ A) (hD : D.card = q)
    {distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    (hdist : ∀ S : Finset (Fin K), distort S ≠ trueGrad S) :
    let G := detectionGraph K r (fixedDisagreementAttack (r := r) trueGrad A D distort)
    G.IsMaximumClique (Finset.univ \ A) ∧
      G.IsMaximumClique (Finset.univ \ D) ∧
      (Finset.univ \ A : Finset (Fin K)) ≠ Finset.univ \ D ∧
      detectHonestWorkers G = none := by
  intro G
  have hr2 : 2 ≤ r := by omega
  have hcons := fixedDisagreementAttack_honestConsistent (r := r) trueGrad A D distort
  have hHnclq : G.IsNClique (K - q) (Finset.univ \ A) := hA ▸ honest_isNClique hr2 hcons
  have hM1clq : G.IsClique ((Finset.univ \ D : Finset (Fin K)) : Set (Fin K)) :=
    fixedDisagreementAttack_isClique_alt hr2 trueGrad A D distort
  have hM1card : (Finset.univ \ D : Finset (Fin K)).card = K - q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hD]
  have hclique_le : ∀ C : Finset (Fin K), G.IsClique (C : Set (Fin K)) → C.card ≤ K - q := by
    intro C hC
    by_cases hCA : (C ∩ A).Nonempty
    · obtain ⟨u, hu⟩ := hCA
      rw [Finset.mem_inter] at hu
      have hsub : C ⊆ Finset.univ \ D := by
        intro w hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwD ↦ ?_⟩
        have hwA : w ∉ A := (Finset.mem_sdiff.mp (hDH hwD)).2
        have huw : u ≠ w := fun h ↦ hwA (h ▸ hu.2)
        exact fixedDisagreementAttack_not_adj_adv_disagreement
          hr hr3 hq trueGrad hA hDH hD hdist hu.2 hwD (hC hu.1 hw huw)
      exact (Finset.card_le_card hsub).trans hM1card.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hCA
      have hsub : C ⊆ Finset.univ \ A := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvA ↦ ?_⟩
        have hvI : v ∈ C ∩ A := Finset.mem_inter.mpr ⟨hv, hvA⟩
        rw [hCA] at hvI
        exact Finset.notMem_empty v hvI
      exact (Finset.card_le_card hsub).trans hHnclq.card_eq.le
  have hHmax : G.IsMaximumClique (Finset.univ \ A) :=
    ⟨hHnclq.isClique, fun C hC ↦ (hclique_le C hC).trans_eq hHnclq.card_eq.symm⟩
  have hM1max : G.IsMaximumClique (Finset.univ \ D) :=
    ⟨hM1clq, fun C hC ↦ (hclique_le C hC).trans_eq hM1card.symm⟩
  have hne : (Finset.univ \ A : Finset (Fin K)) ≠ Finset.univ \ D := by
    have hqpos : 0 < D.card := by
      rw [hD]
      obtain ⟨m, rfl⟩ := hr
      omega
    obtain ⟨w, hwD⟩ := Finset.card_pos.mp hqpos
    intro heq
    have hw1 : w ∈ (Finset.univ \ A : Finset (Fin K)) := hDH hwD
    rw [heq, Finset.mem_sdiff] at hw1
    exact hw1.2 hwD
  refine ⟨hHmax, hM1max, hne, ?_⟩
  exact detectHonestWorkers_eq_none_iff.mpr ⟨Finset.univ \ A, Finset.univ \ D, hHmax, hM1max, hne⟩

/-- Files whose Case 2 majority-vote gradient differs from the true file gradient. -/
@[expose, nolint defsWithUnderscore]
noncomputable def case2CorruptedFiles (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    Finset (Finset (Fin K)) := by
  classical
  exact (fileSubsets K r).filter fun S ↦ majorityVote r report S ≠ trueGrad S

/-- Definitional unfolding of `case2CorruptedFiles`. -/
theorem case2CorruptedFiles_def (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun S ↦ majorityVote r report S ≠ trueGrad S] :
    case2CorruptedFiles K r trueGrad report =
      (fileSubsets K r).filter fun S ↦ majorityVote r report S ≠ trueGrad S := by
  classical
  rw [case2CorruptedFiles]
  congr 1

@[grind =]
theorem mem_case2CorruptedFiles_iff {K r d : ℕ}
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin K)} :
    S ∈ case2CorruptedFiles K r trueGrad report ↔
      S.card = r ∧ majorityVote r report S ≠ trueGrad S := by
  classical
  simp [case2CorruptedFiles]

/-- Detection failure and exact majority-corrupted file count under `fixedDisagreementAttack`:
`detectHonestWorkers` returns `none` and `2 * (case2CorruptedFiles K r trueGrad report).card =
(2 * q).choose r`. -/
theorem fixedDisagreementAttack_card_corrupted {K r q d : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hq : (r + 1) / 2 ≤ q)
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    {A D : Finset (Fin K)} (hA : A.card = q) (hDH : D ⊆ Finset.univ \ A) (hD : D.card = q)
    {distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    (hdist : ∀ S : Finset (Fin K), distort S ≠ trueGrad S) :
    let report := fixedDisagreementAttack (r := r) trueGrad A D distort
    detectHonestWorkers (detectionGraph K r report) = none ∧
      2 * (case2CorruptedFiles K r trueGrad report).card = (2 * q).choose r := by
  classical
  intro report
  have htwo := fixedDisagreementAttack_two_maxCliques
    hr hr3 hq trueGrad hA hDH hD hdist
  refine ⟨htwo.2.2.2, ?_⟩
  have hdisj : Disjoint A D :=
    Finset.disjoint_of_subset_right hDH disjoint_sdiff_self_right
  have hiff : ∀ S ∈ fileSubsets K r,
      majorityVote r report S ≠ trueGrad S ↔
        S ∈ corruptedFilesOfDisagreement K r A (fun _ ↦ D) := by
    intro S hS
    rw [mem_fileSubsets_iff] at hS
    by_cases hcond : S ⊆ A ∪ D ∧ (r + 1) / 2 ≤ (S ∩ A).card
    · have hmaj : IsMajorityGradient r report S (distort S) := by
        rw [isMajorityGradient_iff, majorityThreshold_def]
        have hsub : S ∩ A ⊆ S.filter fun u ↦ report S u = distort S := by
          intro u hu
          rw [Finset.mem_inter] at hu
          refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
          simp [report, fixedDisagreementAttack, hu.2, hcond]
        exact hcond.2.trans (Finset.card_le_card hsub)
      rw [majorityVote_eq_of_isMajority hr report hS hmaj]
      simp only [hdist S, ne_eq, not_false_eq_true, true_iff]
      rw [corruptedFilesOfDisagreement, Finset.mem_biUnion]
      refine ⟨(S ∩ A).card, Finset.mem_Icc.mpr ⟨hcond.2, ?_⟩, ?_⟩
      · rw [← hS]
        exact Finset.card_le_card Finset.inter_subset_left
      · rw [mem_activeAdvFiles_iff]
        refine ⟨hS, S ∩ A, Finset.subset_inter Finset.inter_subset_right Finset.inter_subset_left,
          rfl, fun v hv _ _ ↦ ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_inter] at hv
        exact (Finset.mem_union.mp (hcond.1 hv.1)).resolve_left fun hvA ↦ hv.2 ⟨hv.1, hvA⟩
    · have hmaj : IsMajorityGradient r report S (trueGrad S) := by
        rw [isMajorityGradient_iff, majorityThreshold_def]
        have hsub : S ⊆ S.filter fun u ↦ report S u = trueGrad S := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨hu, ?_⟩
          simp [report, fixedDisagreementAttack, hcond]
        have hle : (r + 1) / 2 ≤ S.card := by
          obtain ⟨m, rfl⟩ := hr
          omega
        exact hle.trans (Finset.card_le_card hsub)
      rw [majorityVote_eq_of_isMajority hr report hS hmaj]
      simp only [ne_eq, not_true_eq_false, false_iff]
      intro hmem
      rw [corruptedFilesOfDisagreement, Finset.mem_biUnion] at hmem
      obtain ⟨j, hj, hSact⟩ := hmem
      rw [Finset.mem_Icc] at hj
      rw [mem_activeAdvFiles_iff] at hSact
      obtain ⟨_, A', hA'sub, hA'card, hmemD⟩ := hSact
      have hj1 : 1 ≤ j := by
        obtain ⟨m, rfl⟩ := hr
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hA'card.symm ▸ hj1)
      have hA'A : A' ⊆ A := hA'sub.trans Finset.inter_subset_left
      have hA'S : A' ⊆ S := hA'sub.trans Finset.inter_subset_right
      have hSAD : S ⊆ A ∪ D := by
        intro v hvS
        rw [Finset.mem_union]
        by_cases hvA' : v ∈ A'
        · exact Or.inl (hA'A hvA')
        · exact Or.inr (hmemD v (Finset.mem_sdiff.mpr ⟨hvS, hvA'⟩) i₀ hi₀)
      have hSA : (r + 1) / 2 ≤ (S ∩ A).card :=
        hj.1.trans (hA'card ▸ Finset.card_le_card (Finset.subset_inter hA'S hA'A))
      exact hcond ⟨hSAD, hSA⟩
  have hfilter_eq : case2CorruptedFiles K r trueGrad report =
      corruptedFilesOfDisagreement K r A (fun _ ↦ D) := by
    ext S
    rw [mem_case2CorruptedFiles_iff]
    constructor
    · rintro ⟨hSr, hne⟩
      exact (hiff S (mem_fileSubsets_iff.mpr hSr)).mp hne
    · intro hmem
      have hS : S ∈ fileSubsets K r := by
        rw [corruptedFilesOfDisagreement_def, Finset.mem_biUnion] at hmem
        obtain ⟨_, _, hSact⟩ := hmem
        rw [mem_activeAdvFiles_iff] at hSact
        exact mem_fileSubsets_iff.mpr hSact.1
      exact ⟨mem_fileSubsets_iff.mp hS, (hiff S hS).mpr hmem⟩
  rw [hfilter_eq, card_corruptedFilesOfDisagreement_const hr hA hD hdisj]

/-! ### Concrete Figure 2(b) witness (`K = 7, q = 3, r = 3`) -/

/-- Constructive fixed-disagreement attack witness on `(K, q, r, d) = (7, 3, 3, 1)` with
`A = {0, 1, 2}` and `D = {3, 4, 5}`: `detectionGraph` has two distinct maximum cliques
`Finset.univ \ A` and `Finset.univ \ D` of size `4`, `detectHonestWorkers` returns `none`,
and `(case2CorruptedFiles 7 3 trueGrad report).card = 10`. -/
theorem optimalAttack_witness_K7_q3_r3 :
    let A : Finset (Fin 7) := {0, 1, 2}
    let D : Finset (Fin 7) := {3, 4, 5}
    let trueGrad : Finset (Fin 7) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let distort : Finset (Fin 7) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let report := fixedDisagreementAttack (r := 3) trueGrad A D distort
    let G := detectionGraph 7 3 report
    G.IsMaximumClique (Finset.univ \ A) ∧
      G.IsMaximumClique (Finset.univ \ D) ∧
      detectHonestWorkers G = none ∧
      (case2CorruptedFiles 7 3 trueGrad report).card = 10 := by
  intro A D trueGrad distort report G
  have hdist : ∀ S : Finset (Fin 7), distort S ≠ trueGrad S := by
    intro S heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    simp [distort, trueGrad] at h0
  have hr : Odd 3 := ⟨1, rfl⟩
  have hA : A.card = 3 := by decide
  have hDH : D ⊆ Finset.univ \ A := by decide
  have hD : D.card = 3 := by decide
  have htwo := fixedDisagreementAttack_two_maxCliques
    hr (by omega) (by omega) trueGrad hA hDH hD hdist
  have hcard := fixedDisagreementAttack_card_corrupted
    hr (by omega) (by omega) trueGrad hA hDH hD hdist
  refine ⟨htwo.1, htwo.2.1, htwo.2.2.2, ?_⟩
  have h20 : (2 * 3).choose 3 = 20 := by decide
  have h2c : 2 * (case2CorruptedFiles 7 3 trueGrad report).card = 20 := hcard.2.trans h20
  omega

end Papers.arxiv_2108_02416
