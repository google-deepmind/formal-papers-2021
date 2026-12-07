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

public import Papers.arxiv_2108_02416.OptimalAttack
public import Papers.arxiv_2108_02416.WeakAttack

import Mathlib.Tactic.NormNum
import TauCeti.Data.Finset.Powerset

/-!
# Protocol-Level Distortion Bounds, Counterexamples, and Repaired Optimality

This module formalizes the end-to-end protocol distortion counts `aspisMinCorruptedCount` and
`aspisMaxCorruptedCount` across both branches of Algorithm 1 and Algorithm 3
(`arXiv:2108.02416v3`, Sections 2, 4, and Theorem 1), establishes explicit counterexamples to
the unrestricted optimality claim of Theorem 1, and proves sharp repaired optimality theorems:

1. **Counterexample 1 (`theorem1_counterexample_case1_K15_q4_r3`)**: Using the parameters
   $(K, f, l, r) = (15, 455, 91, 3)$ and $q = 4 < K / 2$ from Table 1 of the paper, if all
   $q = 4$ adversaries agree with $8$ honest workers and disagree with a fixed subset $D$ of
   $3 < q$ honest workers, every node still satisfies $\deg_{\mathbf{G}}(u) \ge 10 = K - q - 1$,
   yet $\mathbf{G}$ has a unique maximum clique $M_1 = A \cup (H \setminus D)$ of size $12 > 11$,
   triggering Case 1 and corrupting or omitting $35 > 28 = \frac{1}{2} \binom{8}{3}$ files ($34$
   active corrupted files plus $1$ omitted file $D$).
2. **Counterexample 2 (`theorem1_counterexample_case2_K25_q7_r3`)**: For $(K, q, r) = (25, 7, 3)$
   ($q < K / 2$), $6$ adversaries disagreeing with all $18$ honest workers while the $7$-th
   adversary disagrees with $1$ honest worker and the $6$ adversaries produce two maximum cliques
   of size $18$ (triggering Case 2 majority voting without excluding the $6$ low-degree
   adversaries) and corrupt $290 > 182 = \frac{1}{2} \binom{14}{3}$ files.
3. **Repaired Theorem 1 (`repaired_theorem1_case2_degree_bound`,
   `repaired_theorem1_case2_degree_attained`, `repaired_theorem1_case1_bound`,
   `repaired_theorem1_case1_attained`, `repaired_theorem1_small_q`,
   `repaired_theorem1_universal_bound`)**:
   - In Case 2 (unsuccessful detection), whenever every adversary $u \in A$ satisfies
     $\deg_{\mathbf{G}}(u) \ge K - q - 1$, the number of majority-corrupted files is at most
     $\frac{1}{2} \binom{2q}{r}$, and for $q < K / 2$, odd $r \ge 3$, $r' \le q$, $d \ge 1$
     this bound is tight.
   - In Case 1 (unique maximum clique $M$), at most $\binom{2q - 1}{r}$ files are corrupted or
     omitted (and $|A| \text{ choose } r \le \binom{q}{r}$ omitted files when $M = H$, matching
     Section 4.1); this bound $\binom{2q - 1}{r}$ is tight whenever $r \le 2q - 1$ and $2q < K$.
   - When $q < (r + 1) / 2$, $0 = \frac{1}{2}\binom{2q}{r}$ files are corrupted or omitted
     unconditionally.
   - Across all unrestricted strategies (Case 1 and Case 2 combined), every attack corrupts or
     omits at most $\max\bigl(\binom{2q - 1}{r},\; \frac{1}{2}\binom{2q}{r} +
     \sum_{j = r'}^{r} \binom{q - 1}{j} \binom{K - q + 1}{r - j}\bigr)$ files.

## Main declarations

- `Papers.arxiv_2108_02416.aspisMinCorruptedFiles`,
  `Papers.arxiv_2108_02416.aspisMaxCorruptedFiles`,
  `Papers.arxiv_2108_02416.aspisMinCorruptedCount`,
  `Papers.arxiv_2108_02416.aspisMaxCorruptedCount`: protocol-level corrupted/omitted file sets
  and counts across Case 1 and Case 2.
- `Papers.arxiv_2108_02416.weakAttack_aspisCorruptedCount_eq`: under `IsWeakAttack`,
  `aspisMinCorruptedCount` and `aspisMaxCorruptedCount` both equal $\binom{q}{r}$ (Section 4.1).
- `Papers.arxiv_2108_02416.theorem1_counterexample_case1_K15_q4_r3`: Case 1 counterexample
  with $(K, q, r) = (15, 4, 3)$ yielding $35 > 28$ corrupted/omitted files.
- `Papers.arxiv_2108_02416.theorem1_counterexample_case2_K25_q7_r3`: Case 2 counterexample
  with $(K, q, r) = (25, 7, 3)$ yielding $290 > 182$ corrupted files.
- `Papers.arxiv_2108_02416.repaired_theorem1_case2_degree_bound`,
  `Papers.arxiv_2108_02416.repaired_theorem1_case2_degree_attained`,
  `Papers.arxiv_2108_02416.repaired_theorem1_case1_bound`,
  `Papers.arxiv_2108_02416.repaired_theorem1_case1_attained`,
  `Papers.arxiv_2108_02416.repaired_theorem1_small_q`,
  `Papers.arxiv_2108_02416.repaired_theorem1_universal_bound`: sharp repaired optimality
  theorems.

## Source correspondence

From `mlsys_2022.tex` (`arXiv:2108.02416v3`):

- Section 4.1: `weakAttack_aspisCorruptedCount_eq`.
- Section 4.2 (Theorem 1, first sentence): counterexamples `theorem1_counterexample_case1_K15_q4_r3`
  and `theorem1_counterexample_case2_K25_q7_r3`; repaired statements
  `repaired_theorem1_case2_degree_bound`, `repaired_theorem1_case2_degree_attained`,
  `repaired_theorem1_case1_bound`, `repaired_theorem1_case1_attained`,
  `repaired_theorem1_small_q`, `repaired_theorem1_universal_bound`.

## Formalization Notes

Documents and resolves the discrepancy in Theorem 1 (see `README.md#formalization-notes`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2108_02416

/-! ### Protocol-level corrupted file counts across Case 1 and Case 2 -/

/-- Conservative set of corrupted or omitted files under Aspis detection and aggregation: when
`detectHonestWorkers` returns `some M`, files `S ∈ fileSubsets K r` that are either omitted
(`S ∩ M = ∅`) or have every worker in `S ∩ M` returning a distorted gradient; when it returns
`none`, files in `case2CorruptedFiles K r trueGrad report`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aspisMinCorruptedFiles (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    Finset (Finset (Fin K)) := by
  classical
  exact match detectHonestWorkers (detectionGraph K r report) with
  | some M => (fileSubsets K r).filter fun S ↦
      S ∩ M = ∅ ∨ ∀ u ∈ S ∩ M, report S u ≠ trueGrad S
  | none => case2CorruptedFiles K r trueGrad report

/-- Worst-case tie-breaking set of corrupted or omitted files under Aspis detection and
aggregation: when `detectHonestWorkers` returns `some M`, files `S ∈ fileSubsets K r` that are
either omitted (`S ∩ M = ∅`) or have at least one worker in `S ∩ M` returning a distorted
gradient; when it returns `none`, files in `case2CorruptedFiles K r trueGrad report`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aspisMaxCorruptedFiles (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    Finset (Finset (Fin K)) := by
  classical
  exact match detectHonestWorkers (detectionGraph K r report) with
  | some M => (fileSubsets K r).filter fun S ↦
      S ∩ M = ∅ ∨ ∃ u ∈ S ∩ M, report S u ≠ trueGrad S
  | none => case2CorruptedFiles K r trueGrad report

/-- Conservative count of corrupted or omitted files under Aspis detection and aggregation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aspisMinCorruptedCount (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (aspisMinCorruptedFiles K r trueGrad report).card

/-- Worst-case tie-breaking count of corrupted or omitted files under Aspis detection and
aggregation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aspisMaxCorruptedCount (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (aspisMaxCorruptedFiles K r trueGrad report).card

/-- `aspisMinCorruptedCount` is always at most `aspisMaxCorruptedCount`. -/
theorem aspisMinCorruptedCount_le_max (K r : ℕ) {d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    aspisMinCorruptedCount K r trueGrad report ≤
      aspisMaxCorruptedCount K r trueGrad report := by
  classical
  unfold aspisMinCorruptedCount aspisMaxCorruptedCount
    aspisMinCorruptedFiles aspisMaxCorruptedFiles
  rcases detectHonestWorkers (detectionGraph K r report) with _ | M
  · exact le_rfl
  · refine Finset.card_le_card fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, ?_⟩
    rcases hS.2 with h_empty | hall
    · exact Or.inl h_empty
    · by_cases hne : (S ∩ M).Nonempty
      · obtain ⟨u, hu⟩ := hne
        exact Or.inr ⟨u, hu, hall u hu⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- Under a weak attack (`IsWeakAttack`), `aspisMinCorruptedCount` and `aspisMaxCorruptedCount`
both equal `q.choose r`, matching Section 4.1 and `WeakAttack.lean`. -/
theorem weakAttack_aspisCorruptedCount_eq {K r q d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} (hA : A.card = q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report) :
    aspisMinCorruptedCount K r trueGrad report = q.choose r ∧
      aspisMaxCorruptedCount K r trueGrad report = q.choose r := by
  classical
  let H : Finset (Fin K) := Finset.univ \ A
  have hdet : detectHonestWorkers (detectionGraph K r report) = some H :=
    weakAttack_detection_succeeds hr hA hK hweak
  have hmax := (weakAttack_unique_maxClique hr hA hK hweak).1
  have hfiles_max : aspisMaxCorruptedFiles K r trueGrad report = A.powersetCard r := by
    rw [aspisMaxCorruptedFiles, hdet]
    ext S
    rw [Finset.mem_filter, mem_fileSubsets_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSr, h_empty | ⟨u, hu, hne⟩⟩
      · refine ⟨fun v hv ↦ ?_, hSr⟩
        by_contra hvA
        have hvI : v ∈ S ∩ H :=
          Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩⟩
        rw [h_empty] at hvI
        exact Finset.notMem_empty v hvI
      · exfalso
        rw [Finset.mem_inter] at hu
        have hSH : (S ∩ (H \ A)).Nonempty :=
          ⟨u, Finset.mem_inter.mpr
            ⟨hu.1, Finset.mem_sdiff.mpr ⟨hu.2, (Finset.mem_sdiff.mp hu.2).2⟩⟩⟩
        exact hne (case1_worker_eq_true_of_honest_inter hr hweak.1 hmax.isClique
          (mem_fileSubsets_iff.mpr hSr) hSH (Finset.mem_inter.mpr hu))
    · rintro ⟨hSA, hSr⟩
      refine ⟨hSr, Or.inl ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_inter, Finset.mem_sdiff] at hv
      exact hv.2.2 (hSA hv.1)
  have hfiles_min : aspisMinCorruptedFiles K r trueGrad report = A.powersetCard r := by
    rw [aspisMinCorruptedFiles, hdet]
    ext S
    rw [Finset.mem_filter, mem_fileSubsets_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSr, h_empty | hall⟩
      · refine ⟨fun v hv ↦ ?_, hSr⟩
        by_contra hvA
        have hvI : v ∈ S ∩ H :=
          Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩⟩
        rw [h_empty] at hvI
        exact Finset.notMem_empty v hvI
      · refine ⟨fun v hv ↦ ?_, hSr⟩
        by_contra hvA
        have hvM : v ∈ S ∩ H :=
          Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩⟩
        exact hall v hvM (hweak.1 S (mem_fileSubsets_iff.mpr hSr) v hv hvA)
    · rintro ⟨hSA, hSr⟩
      refine ⟨hSr, Or.inl ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_inter, Finset.mem_sdiff] at hv
      exact hv.2.2 (hSA hv.1)
  refine ⟨?_, ?_⟩
  · rw [aspisMinCorruptedCount, hfiles_min, Finset.card_powersetCard, hA]
  · rw [aspisMaxCorruptedCount, hfiles_max, Finset.card_powersetCard, hA]

/-! ### Counterexample 1: Case 1 unique-clique attack (`K = 15, q = 4, r = 3`) -/

/-- Small-disagreement attack (`D ⊂ H` with `|D| = d₁ < q`): adversaries `u ∈ A` distort every
file `S ⊆ A ∪ D` meeting `A`, creating a unique maximum clique `Finset.univ \ D` of size
`K - d₁ > K - q`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniqueCliqueAttack {K d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (A D : Finset (Fin K))
    (distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) (u : Fin K) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if u ∈ A ∧ S ⊆ A ∪ D ∧ (S ∩ A).Nonempty then distort S else trueGrad S

private lemma uniqueCliqueAttack_honestConsistent {K r d : ℕ}
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (A D : Finset (Fin K))
    (distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) :
    IsHonestConsistent K r A trueGrad (uniqueCliqueAttack trueGrad A D distort) := by
  classical
  intro S _ u _ huA
  simp [uniqueCliqueAttack, huA]

private lemma uniqueCliqueAttack_spec {K r q d₁ d : ℕ}
    (hr2 : 2 ≤ r) (hd₁q : d₁ < q) (hrqd : r ≤ q + d₁)
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    {A D : Finset (Fin K)} (hA : A.card = q) (hDH : D ⊆ Finset.univ \ A) (hD : D.card = d₁)
    {distort : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    (hdist : ∀ S : Finset (Fin K), distort S ≠ trueGrad S) :
    let report := uniqueCliqueAttack trueGrad A D distort
    let G := detectionGraph K r report
    detectHonestWorkers G = some (Finset.univ \ D) ∧
      (∀ [DecidableRel G.Adj] (u : Fin K), K - q - 1 ≤ G.degree u) ∧
      aspisMinCorruptedCount K r trueGrad report = (q + d₁).choose r := by
  classical
  intro report G
  have hdisj : Disjoint A D :=
    Finset.disjoint_of_subset_right hDH disjoint_sdiff_self_right
  have hqdK : q + d₁ ≤ K := by
    have hle := Finset.card_le_card (Finset.subset_univ (A ∪ D))
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hA, hD] at hle
  have hcons := uniqueCliqueAttack_honestConsistent (r := r) trueGrad A D distort
  let M₁ : Finset (Fin K) := Finset.univ \ D
  have hM₁card : M₁.card = K - d₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hD]
  have hM₁clq : G.IsClique (M₁ : Set (Fin K)) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_sdiff] at hu hv
    rw [detectionGraph_adj_iff hr2]
    refine ⟨huv, fun S hS ↦ ?_⟩
    rw [mem_commonFiles_iff] at hS
    simp only [report, uniqueCliqueAttack]
    by_cases hcond : S ⊆ A ∪ D ∧ (S ∩ A).Nonempty
    · have huA : u ∈ A := (Finset.mem_union.mp (hcond.1 hS.2.1)).resolve_right hu.2
      have hvA : v ∈ A := (Finset.mem_union.mp (hcond.1 hS.2.2)).resolve_right hv.2
      simp [huA, hvA, hcond]
    · simp [hcond]
  have hnot_adj : ∀ u ∈ A, ∀ w ∈ D, ¬ G.Adj u w := by
    intro u hu w hw
    have hwA : w ∉ A := (Finset.mem_sdiff.mp (hDH hw)).2
    have huw : u ≠ w := fun h ↦ hwA (h ▸ hu)
    rw [detectionGraph_adj_iff hr2, not_and, not_forall]
    intro _
    push Not
    let U := A ∪ D
    have hUcard : U.card = q + d₁ := by
      rw [Finset.card_union_of_disjoint hdisj, hA, hD]
    have huU : u ∈ U := Finset.mem_union_left D hu
    have hwU : w ∈ U.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_union_right A hw⟩
    have hsub : r - 2 ≤ ((U.erase u).erase w).card := by
      rw [Finset.card_erase_of_mem hwU, Finset.card_erase_of_mem huU, hUcard]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsub
    have hwT : w ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
    have huT : u ∉ T :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
    have huwT : u ∉ insert w T := by simp [huw, huT]
    let S := insert u (insert w T)
    have hScard : S.card = r := by
      rw [Finset.card_insert_of_notMem huwT, Finset.card_insert_of_notMem hwT, hTcard]
      omega
    have huS : u ∈ S := Finset.mem_insert_self u _
    have hwS : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self w T)
    have hSU : S ⊆ U := by
      refine Finset.insert_subset_iff.mpr
        ⟨huU, Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right A hw, ?_⟩⟩
      exact hTsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hSA : (S ∩ A).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huS, hu⟩⟩
    refine ⟨S, mem_commonFiles_iff.mpr ⟨hScard, huS, hwS⟩, ?_⟩
    dsimp only [report, uniqueCliqueAttack]
    rw [ite_eq_left ⟨hu, hSU, hSA⟩, ite_eq_right (fun h ↦ hwA h.1)]
    exact hdist S
  have hclique_bound : ∀ C : Finset (Fin K), G.IsClique (C : Set (Fin K)) →
      C ⊆ M₁ ∨ C.card ≤ K - q := by
    intro C hC
    by_cases hCA : (C ∩ A).Nonempty
    · left
      obtain ⟨u, hu⟩ := hCA
      rw [Finset.mem_inter] at hu
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwD ↦ ?_⟩
      have hwA : w ∉ A := (Finset.mem_sdiff.mp (hDH hwD)).2
      have huw : u ≠ w := fun h ↦ hwA (h ▸ hu.2)
      exact hnot_adj u hu.2 w hwD (hC hu.1 hw huw)
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at hCA
      have hsub : C ⊆ Finset.univ \ A := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvA ↦ ?_⟩
        have hvI : v ∈ C ∩ A := Finset.mem_inter.mpr ⟨hv, hvA⟩
        rw [hCA] at hvI
        exact Finset.notMem_empty v hvI
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA] at hcard
      exact hcard
  have huniq : HasUniqueMaxClique G M₁ := by
    refine ⟨⟨hM₁clq, fun C hC ↦ ?_⟩, fun C hC ↦ ?_⟩
    · rcases hclique_bound C hC with hsub | hle
      · exact Finset.card_le_card hsub
      · omega
    · rcases hclique_bound C hC.isClique with hsub | hle
      · exact Finset.eq_of_subset_of_card_le hsub (hC.maximum M₁ hM₁clq)
      · have hle2 := hC.maximum M₁ hM₁clq
        omega
  have hdet : detectHonestWorkers G = some M₁ := detectHonestWorkers_eq_some_iff.mpr huniq
  refine ⟨hdet, fun u ↦ ?_, ?_⟩
  · by_cases huM : u ∈ M₁
    · have hsub : M₁.erase u ⊆ G.neighborFinset u := by
        intro v hv
        rw [Finset.mem_erase] at hv
        rw [SimpleGraph.mem_neighborFinset]
        exact hM₁clq huM hv.2 hv.1.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem huM, hM₁card, SimpleGraph.card_neighborFinset_eq_degree]
        at hcard
      omega
    · have huA : u ∉ A := by
        intro h
        exact huM (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisj h⟩)
      have hdeg := le_degree_of_honest hr2 hcons huA
      rw [hA] at hdeg
      exact hdeg
  · have hfiles : aspisMinCorruptedFiles K r trueGrad report = (A ∪ D).powersetCard r := by
      rw [aspisMinCorruptedFiles, hdet]
      ext S
      simp only [Finset.mem_filter, mem_fileSubsets_iff, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSr, h_empty | hall⟩
        · refine ⟨fun v hv ↦ ?_, hSr⟩
          by_contra hvAD
          have hvD : v ∉ D := fun h ↦ hvAD (Finset.mem_union_right A h)
          have hvI : v ∈ S ∩ M₁ :=
            Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvD⟩⟩
          rw [h_empty] at hvI
          exact Finset.notMem_empty v hvI
        · by_cases hne : (S ∩ M₁).Nonempty
          · obtain ⟨u, huSM⟩ := hne
            have hne' : report S u ≠ trueGrad S := hall u huSM
            dsimp only [report, uniqueCliqueAttack] at hne'
            split_ifs at hne' with hcond
            · exact ⟨hcond.2.1, hSr⟩
            · exact False.elim (hne' rfl)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨fun v hv ↦ ?_, hSr⟩
            by_contra hvAD
            have hvD : v ∉ D := fun h ↦ hvAD (Finset.mem_union_right A h)
            have hvI : v ∈ S ∩ M₁ :=
              Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvD⟩⟩
            rw [hne] at hvI
            exact Finset.notMem_empty v hvI
      · rintro ⟨hSAD, hSr⟩
        refine ⟨hSr, ?_⟩
        by_cases hne : (S ∩ M₁).Nonempty
        · right
          obtain ⟨u₀, hu₀M⟩ := hne
          rw [Finset.mem_inter, Finset.mem_sdiff] at hu₀M
          have hu₀A : u₀ ∈ A := (Finset.mem_union.mp (hSAD hu₀M.1)).resolve_right hu₀M.2.2
          intro u huSM
          rw [Finset.mem_inter, Finset.mem_sdiff] at huSM
          have huA : u ∈ A := (Finset.mem_union.mp (hSAD huSM.1)).resolve_right huSM.2.2
          dsimp only [report, uniqueCliqueAttack]
          rw [ite_eq_left ⟨huA, hSAD, ⟨u₀, Finset.mem_inter.mpr ⟨hu₀M.1, hu₀A⟩⟩⟩]
          exact hdist S
        · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [aspisMinCorruptedCount, hfiles, Finset.card_powersetCard,
      Finset.card_union_of_disjoint hdisj, hA, hD]

/-- Constructive unique-clique witness for `(K, q, r) = (15, 4, 3)` with `2 * 4 < 15`: every
worker satisfies `15 - 4 - 1 ≤ degree u`, yet `detectHonestWorkers` selects the unique maximum
clique `Finset.univ \ D` of size `12` and `aspisMinCorruptedCount` equals `35` (`34` active
corrupted files plus `1` omitted file `D`), strictly exceeding `(2 * 4).choose 3 / 2 = 28`. -/
theorem theorem1_counterexample_case1_K15_q4_r3 :
    let A : Finset (Fin 15) := {0, 1, 2, 3}
    let D : Finset (Fin 15) := {4, 5, 6}
    let trueGrad : Finset (Fin 15) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let distort : Finset (Fin 15) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let report := uniqueCliqueAttack trueGrad A D distort
    A.card = 4 ∧ 2 * 4 < 15 ∧ Odd 3 ∧
      IsHonestConsistent 15 3 A trueGrad report ∧
      (∀ [DecidableRel (detectionGraph 15 3 report).Adj] (u : Fin 15),
        15 - 4 - 1 ≤ (detectionGraph 15 3 report).degree u) ∧
      detectHonestWorkers (detectionGraph 15 3 report) = some (Finset.univ \ D) ∧
      aspisMinCorruptedCount 15 3 trueGrad report = 35 ∧
      (2 * 4).choose 3 < 2 * aspisMinCorruptedCount 15 3 trueGrad report := by
  intro A D trueGrad distort report
  have hdist : ∀ S : Finset (Fin 15), distort S ≠ trueGrad S := by
    intro S heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    simp [distort, trueGrad] at h0
  have hA : A.card = 4 := by decide
  have hDH : D ⊆ Finset.univ \ A := by decide
  have hD : D.card = 3 := by decide
  have hspec := uniqueCliqueAttack_spec
    (K := 15) (r := 3) (q := 4) (d₁ := 3) (d := 1)
    (by omega) (by omega) (by omega) trueGrad hA hDH hD hdist
  have h35 : Nat.choose 7 3 = 35 := by decide
  have hcnt : aspisMinCorruptedCount 15 3 trueGrad report = 35 := by
    rw [hspec.2.2, h35]
  refine ⟨hA, by omega, ⟨1, rfl⟩, uniqueCliqueAttack_honestConsistent trueGrad A D distort,
    hspec.2.1, hspec.1, hcnt, ?_⟩
  have h56 : (2 * 4).choose 3 = 56 := by decide
  rw [hcnt, h56]
  norm_num

/-! ### Counterexample 2: Case 2 unrestricted-degree attack (`K = 25, q = 7, r = 3`) -/

/-- High-disagreement adversarial subset `{0, 1, 2, 3, 4, 5}` in `splitDegreeCase2Attack`. -/
@[expose, nolint defsWithUnderscore]
def ce2Bhigh : Finset (Fin 25) := {0, 1, 2, 3, 4, 5}

/-- Full adversarial worker subset `{0, 1, 2, 3, 4, 5, 6}` in `splitDegreeCase2Attack`. -/
@[expose, nolint defsWithUnderscore]
def ce2A : Finset (Fin 25) := {0, 1, 2, 3, 4, 5, 6}

/-- Honest worker subset `Finset.univ \ ce2A` in `splitDegreeCase2Attack`. -/
@[expose, nolint defsWithUnderscore]
def ce2H : Finset (Fin 25) := Finset.univ \ ce2A

/-- Split-degree attack (`K = 25, q = 7, r = 3`): `ce2Bhigh` (`6` adversaries) disagrees with all
`18` honest workers and with adversary `6`, while adversary `6` agrees with `17` honest workers and
disagrees with honest worker `7` on `{0, 6, 7}`. Both `H` and `insert 6 (H.erase 7)` are maximum
cliques of size `18` (`detectHonestWorkers = none`), and `290 > 182` files are majority-corrupted.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def splitDegreeCase2Attack {d : ℕ}
    (trueGrad : Finset (Fin 25) → EuclideanSpace ℝ (Fin d))
    (distort : Finset (Fin 25) → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin 25)) (u : Fin 25) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if (u ∈ ce2Bhigh ∧ S ⊆ ce2Bhigh ∪ ce2H ∧ 2 ≤ (S ∩ ce2Bhigh).card) ∨
      (u = 6 ∧ S = {0, 6, 7}) then distort S else trueGrad S

/-- Constructive split-degree witness for `(K, q, r) = (25, 7, 3)` with `2 * 7 < 25`:
`detectHonestWorkers` returns `none` and `aspisMinCorruptedCount` equals `290`, strictly
exceeding `(2 * 7).choose 3 / 2 = 182`. -/
theorem theorem1_counterexample_case2_K25_q7_r3 :
    let A : Finset (Fin 25) := {0, 1, 2, 3, 4, 5, 6}
    let trueGrad : Finset (Fin 25) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let distort : Finset (Fin 25) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let report := splitDegreeCase2Attack trueGrad distort
    A.card = 7 ∧ 2 * 7 < 25 ∧ Odd 3 ∧
      IsHonestConsistent 25 3 A trueGrad report ∧
      detectHonestWorkers (detectionGraph 25 3 report) = none ∧
      aspisMinCorruptedCount 25 3 trueGrad report = 290 ∧
      (2 * 7).choose 3 < 2 * aspisMinCorruptedCount 25 3 trueGrad report := by
  classical
  intro A trueGrad distort report
  let Bhigh : Finset (Fin 25) := ce2Bhigh
  let H : Finset (Fin 25) := ce2H
  let Shon : Finset (Fin 25) := H.erase 7
  let M₁ : Finset (Fin 25) := insert 6 Shon
  let G := detectionGraph 25 3 report
  have hdist : ∀ S : Finset (Fin 25), distort S ≠ trueGrad S := by
    intro S heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    simp [distort, trueGrad] at h0
  have hAcard : A.card = 7 := by decide
  have hBcard : Bhigh.card = 6 := by decide
  have hHcard : H.card = 18 := by decide
  have hM₁card : M₁.card = 18 := by decide
  have hcons : IsHonestConsistent 25 3 A trueGrad report := by
    intro S _ u _ huA
    have huB : u ∉ ce2Bhigh := fun h ↦ huA ((by decide : ce2Bhigh ⊆ A) h)
    have hu6 : u ≠ 6 := fun h ↦ huA (h ▸ (by decide : (6 : Fin 25) ∈ A))
    dsimp only [report, splitDegreeCase2Attack]
    rw [ite_eq_right]
    rintro (⟨hB, _⟩ | ⟨h6, _⟩)
    · exact huB hB
    · exact hu6 h6
  have hHnclq : G.IsNClique 18 H := by
    have h := honest_isNClique (K := 25) (r := 3) (by omega) hcons
    rw [hAcard] at h
    exact h
  have hM₁clq : G.IsClique (M₁ : Set (Fin 25)) := by
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    rw [detectionGraph_adj_iff (by omega)]
    refine ⟨huv, fun S hS ↦ ?_⟩
    rw [mem_commonFiles_iff] at hS
    have huB : u ∉ ce2Bhigh :=
      fun h ↦ Finset.disjoint_left.mp (by decide : Disjoint M₁ ce2Bhigh) hu h
    have hvB : v ∉ ce2Bhigh :=
      fun h ↦ Finset.disjoint_left.mp (by decide : Disjoint M₁ ce2Bhigh) hv h
    have hSnot : S ≠ ({0, 6, 7} : Finset (Fin 25)) := by
      intro heq
      subst heq
      rcases Finset.mem_insert.mp hu with rfl | huS
      · have hv7 : v ≠ 7 :=
          fun h ↦ (Finset.mem_erase.mp ((Finset.mem_insert.mp hv).resolve_left huv.symm)).1 h
        have hvH : v ∈ H :=
          (Finset.mem_erase.mp ((Finset.mem_insert.mp hv).resolve_left huv.symm)).2
        rcases Finset.mem_insert.mp hS.2.2 with rfl | hv67
        · exact (by decide : (0 : Fin 25) ∉ H) hvH
        · rcases Finset.mem_insert.mp hv67 with rfl | hv7'
          · exact huv rfl
          · exact hv7 (Finset.mem_singleton.mp hv7')
      · have hu7 : u ≠ 7 := (Finset.mem_erase.mp huS).1
        have huH : u ∈ H := (Finset.mem_erase.mp huS).2
        rcases Finset.mem_insert.mp hS.2.1 with rfl | hu67
        · exact (by decide : (0 : Fin 25) ∉ H) huH
        · rcases Finset.mem_insert.mp hu67 with rfl | hu7'
          · exact (by decide : (6 : Fin 25) ∉ H) huH
          · exact hu7 (Finset.mem_singleton.mp hu7')
    have hnu : ¬ ((u ∈ ce2Bhigh ∧ S ⊆ ce2Bhigh ∪ ce2H ∧ 2 ≤ (S ∩ ce2Bhigh).card) ∨
        (u = 6 ∧ S = {0, 6, 7})) := by
      rintro (⟨hB, _⟩ | ⟨_, hS'⟩)
      · exact huB hB
      · exact hSnot hS'
    have hnv : ¬ ((v ∈ ce2Bhigh ∧ S ⊆ ce2Bhigh ∪ ce2H ∧ 2 ≤ (S ∩ ce2Bhigh).card) ∨
        (v = 6 ∧ S = {0, 6, 7})) := by
      rintro (⟨hB, _⟩ | ⟨_, hS'⟩)
      · exact hvB hB
      · exact hSnot hS'
    dsimp only [report, splitDegreeCase2Attack]
    rw [ite_eq_right hnu, ite_eq_right hnv]
  have hnot_adj_67 : ¬ G.Adj 6 7 := by
    rw [detectionGraph_adj_iff (by omega), not_and, not_forall]
    intro _
    push Not
    let S0 : Finset (Fin 25) := {0, 6, 7}
    have hS0 : S0 ∈ commonFiles 25 3 6 7 :=
      mem_commonFiles_iff.mpr ⟨by decide, by decide, by decide⟩
    refine ⟨S0, hS0, ?_⟩
    have hn7 : ¬ ((7 ∈ ce2Bhigh ∧ S0 ⊆ ce2Bhigh ∪ ce2H ∧ 2 ≤ (S0 ∩ ce2Bhigh).card) ∨
        ((7 : Fin 25) = 6 ∧ S0 = {0, 6, 7})) := by
      rintro (⟨h7B, _⟩ | ⟨h76, _⟩)
      · exact (by decide : (7 : Fin 25) ∉ ce2Bhigh) h7B
      · exact (by decide : (7 : Fin 25) ≠ 6) h76
    dsimp only [report, splitDegreeCase2Attack]
    rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩), ite_eq_right hn7]
    exact hdist S0
  have hnot_adj_BH : ∀ b ∈ Bhigh, ∀ h ∈ H, ¬ G.Adj b h := by
    intro b hb h hh
    have hbh : b ≠ h :=
      fun heq ↦ (Finset.mem_sdiff.mp hh).2 (heq ▸ (by decide : ce2Bhigh ⊆ ce2A) hb)
    rw [detectionGraph_adj_iff (by omega), not_and, not_forall]
    intro _
    push Not
    obtain ⟨b', hb'⟩ := Finset.exists_mem_ne (by rw [hBcard]; omega : 1 < Bhigh.card) b
    have hb'h : b' ≠ h :=
      fun heq ↦ (Finset.mem_sdiff.mp hh).2 (heq ▸ (by decide : ce2Bhigh ⊆ ce2A) hb'.1)
    let S : Finset (Fin 25) := {b, b', h}
    have hb_not : b ∉ ({b', h} : Finset (Fin 25)) := by simp [hb'.2.symm, hbh]
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem hb_not, Finset.card_pair hb'h]
    have hSBH : S ⊆ ce2Bhigh ∪ ce2H := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_union_left ce2H hb
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Finset.mem_union_left ce2H hb'.1
        · rw [Finset.mem_singleton.mp hx2]
          exact Finset.mem_union_right ce2Bhigh hh
    have hSBcard : 2 ≤ (S ∩ ce2Bhigh).card := by
      have hsub : ({b, b'} : Finset (Fin 25)) ⊆ S ∩ ce2Bhigh := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxb | hx1
        · rw [hxb]
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self b _, hb⟩
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self b' _), hb'.1⟩
      exact (Finset.card_pair hb'.2.symm).symm.trans_le (Finset.card_le_card hsub)
    have hhB : h ∉ ce2Bhigh :=
      fun hmem ↦ (Finset.mem_sdiff.mp hh).2 ((by decide : ce2Bhigh ⊆ ce2A) hmem)
    have hh6 : h ≠ 6 :=
      fun heq ↦ (Finset.mem_sdiff.mp hh).2 (heq ▸ (by decide : (6 : Fin 25) ∈ ce2A))
    refine ⟨S, mem_commonFiles_iff.mpr ⟨hScard, Finset.mem_insert_self b _,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self h))⟩, ?_⟩
    have hnh : ¬ ((h ∈ ce2Bhigh ∧ S ⊆ ce2Bhigh ∪ ce2H ∧ 2 ≤ (S ∩ ce2Bhigh).card) ∨
        (h = 6 ∧ S = {0, 6, 7})) := by
      rintro (⟨hB, _⟩ | ⟨h6, _⟩)
      · exact hhB hB
      · exact hh6 h6
    dsimp only [report, splitDegreeCase2Attack]
    rw [ite_eq_left (Or.inl ⟨hb, hSBH, hSBcard⟩), ite_eq_right hnh]
    exact hdist S
  have hclique_le : ∀ C : Finset (Fin 25), G.IsClique (C : Set (Fin 25)) → C.card ≤ 18 := by
    intro C hC
    by_cases hCB : (C ∩ Bhigh).Nonempty
    · obtain ⟨b, hb⟩ := hCB
      rw [Finset.mem_inter] at hb
      have hsub : C ⊆ Finset.univ \ H := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxH ↦ ?_⟩
        have hbx : b ≠ x := fun heq ↦ (Finset.mem_sdiff.mp hxH).2
          (heq ▸ (by decide : ce2Bhigh ⊆ ce2A) hb.2)
        exact hnot_adj_BH b hb.2 x hxH (hC hb.1 hx hbx)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin,
        hHcard] at hcard
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hCB
      have hsub : C ⊆ insert 6 H := by
        intro x hx
        by_cases hxB : x ∈ Bhigh
        · have hxI : x ∈ C ∩ Bhigh := Finset.mem_inter.mpr ⟨hx, hxB⟩
          rw [hCB] at hxI
          exact False.elim (Finset.notMem_empty x hxI)
        · have hxmem : x ∈ insert 6 H := by
            have : Finset.univ \ Bhigh = insert 6 H := by decide
            rw [← this]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩
          exact hxmem
      by_cases h6C : (6 : Fin 25) ∈ C
      · have h7C : (7 : Fin 25) ∉ C := fun h7 ↦ hnot_adj_67 (hC h6C h7 (by decide))
        have hsub' : C ⊆ (insert 6 H).erase 7 := Finset.subset_erase.mpr ⟨hsub, h7C⟩
        have hcard := Finset.card_le_card hsub'
        have h18 : ((insert 6 H).erase 7).card = 18 := by decide
        omega
      · have hsub' : C ⊆ H := by
          intro x hx
          exact (Finset.mem_insert.mp (hsub hx)).resolve_left fun heq ↦ by
            rw [heq] at hx
            exact h6C hx
        exact (Finset.card_le_card hsub').trans hHcard.le
  have hHmax : G.IsMaximumClique H :=
    ⟨hHnclq.isClique, fun C hC ↦ (hclique_le C hC).trans (by omega)⟩
  have hM₁max : G.IsMaximumClique M₁ :=
    ⟨hM₁clq, fun C hC ↦ (hclique_le C hC).trans (by omega)⟩
  have hneHM : H ≠ M₁ := by decide
  have hdet : detectHonestWorkers G = none :=
    detectHonestWorkers_eq_none_iff.mpr ⟨H, M₁, hHmax, hM₁max, hneHM⟩
  have hfiles : case2CorruptedFiles 25 3 trueGrad report =
      ((Bhigh ∪ H).powersetCard 3).filter fun S ↦ 2 ≤ (S ∩ Bhigh).card := by
    ext S
    rw [mem_case2CorruptedFiles_iff, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSr, hmaj_ne⟩
      have hSmem : S ∈ fileSubsets 25 3 := mem_fileSubsets_iff.mpr hSr
      have hge := card_adv_distort_ge_of_majorityVote_ne (K := 25) (r := 3) ⟨1, rfl⟩
        hcons hSmem hmaj_ne
      rw [majorityThreshold_def] at hge
      change 2 ≤ (S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S).card at hge
      by_cases h6S : S = {0, 6, 7}
      · exfalso
        subst h6S
        have hle1 : (({0, 6, 7} : Finset (Fin 25)).filter
            fun u ↦ u ∈ A ∧ report {0, 6, 7} u ≠ trueGrad {0, 6, 7}).card ≤ 1 := by
          have hsub : (({0, 6, 7} : Finset (Fin 25)).filter
              fun u ↦ u ∈ A ∧ report {0, 6, 7} u ≠ trueGrad {0, 6, 7}) ⊆ {6} := by
            intro u hu
            rw [Finset.mem_filter] at hu
            rcases Finset.mem_insert.mp hu.1 with rfl | hu1
            · exfalso
              have hc : ¬ (2 ≤ (({0, 6, 7} : Finset (Fin 25)) ∩ ce2Bhigh).card) := by decide
              apply hu.2.2
              dsimp only [report, splitDegreeCase2Attack]
              rw [ite_eq_right]
              rintro (⟨_, _, h⟩ | ⟨h06, _⟩)
              · exact hc h
              · exact (by decide : (0 : Fin 25) ≠ 6) h06
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact Finset.mem_singleton_self 6
              · rw [Finset.mem_singleton.mp hu2] at hu
                exact False.elim ((by decide : (7 : Fin 25) ∉ A) hu.2.1)
          exact (Finset.card_le_card hsub).trans (Finset.card_singleton 6).le
        omega
      · have hsub1 : (S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S) ⊆ S ∩ Bhigh := by
          intro u hu
          rw [Finset.mem_filter] at hu
          refine Finset.mem_inter.mpr ⟨hu.1, ?_⟩
          by_contra huB
          apply hu.2.2
          dsimp only [report, splitDegreeCase2Attack]
          rw [ite_eq_right]
          rintro (⟨hB, _⟩ | ⟨_, hS0⟩)
          · exact huB hB
          · exact h6S hS0
        have hB2 : 2 ≤ (S ∩ Bhigh).card := hge.trans (Finset.card_le_card hsub1)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ Bhigh).card)
        rw [Finset.mem_inter] at hb
        have hSBH : S ⊆ Bhigh ∪ H := by
          by_contra hnot
          have hsub2 : (S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro u hu
            rw [Finset.mem_filter] at hu
            apply hu.2.2
            dsimp only [report, splitDegreeCase2Attack]
            rw [ite_eq_right]
            rintro (⟨_, hSB, _⟩ | ⟨_, hS0⟩)
            · exact hnot hSB
            · exact h6S hS0
          rw [hsub2, Finset.card_empty] at hge
          omega
        exact ⟨⟨hSBH, hSr⟩, hB2⟩
    · rintro ⟨⟨hSBH, hSr⟩, hB2⟩
      refine ⟨hSr, ?_⟩
      have hmaj : IsMajorityGradient 3 report S (distort S) := by
        rw [isMajorityGradient_iff, majorityThreshold_def]
        have hsub : S ∩ Bhigh ⊆ S.filter fun u ↦ report S u = distort S := by
          intro u hu
          rw [Finset.mem_inter] at hu
          refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
          dsimp only [report, splitDegreeCase2Attack]
          exact ite_eq_left (Or.inl ⟨hu.2, hSBH, hB2⟩)
        exact hB2.trans (Finset.card_le_card hsub)
      rw [majorityVote_eq_of_isMajority (by decide : Odd 3) report hSr hmaj]
      exact hdist S
  have hcnt : aspisMinCorruptedCount 25 3 trueGrad report = 290 := by
    have hcount_eq : aspisMinCorruptedCount 25 3 trueGrad report =
        (((Bhigh ∪ H).powersetCard 3).filter fun S ↦ 2 ≤ (S ∩ Bhigh).card).card := by
      rw [aspisMinCorruptedCount, aspisMinCorruptedFiles, hdet]
      dsimp only
      rw [hfiles]
    rw [hcount_eq]
    have hsplit : ((Bhigh ∪ H).powersetCard 3).filter (fun S ↦ 2 ≤ (S ∩ Bhigh).card) =
        (((Bhigh ∪ H).powersetCard 3).filter fun S ↦ (S ∩ Bhigh).card = 2) ∪
          (((Bhigh ∪ H).powersetCard 3).filter fun S ↦ (S ∩ Bhigh).card = 3) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hge⟩
        have hle : (S ∩ Bhigh).card ≤ 3 :=
          hcard ▸ Finset.card_le_card Finset.inter_subset_left
        have hcases : (S ∩ Bhigh).card = 2 ∨ (S ∩ Bhigh).card = 3 := by omega
        rcases hcases with h | h
        · exact Or.inl ⟨⟨hsub, hcard⟩, h⟩
        · exact Or.inr ⟨⟨hsub, hcard⟩, h⟩
      · rintro (⟨⟨hsub, hcard⟩, h⟩ | ⟨⟨hsub, hcard⟩, h⟩) <;> exact ⟨⟨hsub, hcard⟩, by omega⟩
    have hdisj_f : Disjoint
        (((Bhigh ∪ H).powersetCard 3).filter fun S ↦ (S ∩ Bhigh).card = 2)
        (((Bhigh ∪ H).powersetCard 3).filter fun S ↦ (S ∩ Bhigh).card = 3) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj_f,
      Finset.card_filter_powersetCard_card_inter (Bhigh ∪ H) Bhigh (by omega),
      Finset.card_filter_powersetCard_card_inter (Bhigh ∪ H) Bhigh (by omega)]
    have hdisjBH : Disjoint Bhigh H := by decide
    have hinter : (Bhigh ∪ H) ∩ Bhigh = Bhigh := by
      ext x
      simp
    have hsdiff : (Bhigh ∪ H) \ Bhigh = H := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hxB⟩ ↦ h.resolve_left hxB,
        fun hxH ↦ ⟨Or.inr hxH, Finset.disjoint_right.mp hdisjBH hxH⟩⟩
    rw [hinter, hsdiff, hBcard, hHcard]
    have hc2 : Nat.choose 6 2 = 15 := by decide
    have hc3 : Nat.choose 6 3 = 20 := by decide
    rw [hc2, hc3]
    norm_num
  refine ⟨hAcard, by omega, ⟨1, rfl⟩, hcons, hdet, hcnt, ?_⟩
  have h364 : (2 * 7).choose 3 = 364 := by decide
  rw [hcnt, h364]
  norm_num

/-! ### Repaired Theorem 1 optimality theorems -/

/-- Upper bound on majority-corrupted files under the vertex-degree constraint: whenever
`A.card ≤ q < K`, `Odd r`, `2 ≤ r`, and every adversary `u ∈ A` satisfies
`K - q - 1 ≤ degree u`, the count `(case2CorruptedFiles K r trueGrad report).card` satisfies
`2 * card ≤ (2 * q).choose r`. -/
theorem repaired_theorem1_case2_degree_bound {K r q d : ℕ}
    (hr : Odd r) (hr2 : 2 ≤ r) (hqK : q < K)
    {A : Finset (Fin K)} (hA : A.card ≤ q)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    [DecidableRel (detectionGraph K r report).Adj]
    (hcons : IsHonestConsistent K r A trueGrad report)
    (hdeg : ∀ u ∈ A, K - q - 1 ≤ (detectionGraph K r report).degree u) :
    2 * (case2CorruptedFiles K r trueGrad report).card ≤ (2 * q).choose r := by
  let D : Fin K → Finset (Fin K) := disagreementSet K r report
  have hDcard : ∀ u ∈ A, (D u).card ≤ q := fun u hu ↦
    (le_degree_iff_card_disagreementSet_le report hqK u).mp (hdeg u hu)
  classical
  have hsub : case2CorruptedFiles K r trueGrad report ⊆ corruptedFilesOfDisagreement K r A D := by
    intro S hS
    rw [mem_case2CorruptedFiles_iff] at hS
    have hSmem : S ∈ fileSubsets K r := mem_fileSubsets_iff.mpr hS.1
    have hge := card_adv_distort_ge_of_majorityVote_ne hr hcons hSmem hS.2
    let A' := S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S
    have hA'sub : A' ⊆ A ∩ S := by
      intro u hu
      rw [Finset.mem_filter] at hu
      exact Finset.mem_inter.mpr ⟨hu.2.1, hu.1⟩
    rw [corruptedFilesOfDisagreement_def, Finset.mem_biUnion]
    refine ⟨A'.card, Finset.mem_Icc.mpr ⟨hge, ?_⟩, ?_⟩
    · rw [← hS.1]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · rw [mem_activeAdvFiles_iff]
      refine ⟨hS.1, A', hA'sub, rfl, fun v hv i hi ↦ ?_⟩
      rw [Finset.mem_sdiff] at hv
      rw [Finset.mem_filter] at hi hv
      have hvi : v ≠ i := fun heq ↦ hv.2 ⟨hv.1, heq ▸ hi.2.1, heq ▸ hi.2.2⟩
      have hv_true : report S v = trueGrad S := by
        by_cases hvA : v ∈ A
        · exact not_ne_iff.mp fun hne ↦ hv.2 ⟨hv.1, hvA, hne⟩
        · exact hcons S hSmem v hv.1 hvA
      have hnot_adj : ¬ (detectionGraph K r report).Adj i v := by
        rw [detectionGraph_adj_iff hr2, not_and, not_forall]
        intro _
        push Not
        refine ⟨S, mem_commonFiles_iff.mpr ⟨hS.1, hi.1, hv.1⟩, ?_⟩
        rw [hv_true]
        exact hi.2.2
      exact (mem_disagreementSet_iff report).mpr ⟨hvi, hnot_adj⟩
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans
    (card_corruptedFilesOfDisagreement_le hr A D hA hDcard)

/-- Exact attainment for `repaired_theorem1_case2_degree_bound` when `2 * q < K`, `Odd r`,
`3 ≤ r`, `(r + 1) / 2 ≤ q`, and `0 < d`. -/
theorem repaired_theorem1_case2_degree_attained {K r q d : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hq : (r + 1) / 2 ≤ q) (hK : 2 * q < K)
    (hd : 0 < d) (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) :
    ∃ (A : Finset (Fin K)) (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)),
      A.card = q ∧ IsHonestConsistent K r A trueGrad report ∧
      (∀ [DecidableRel (detectionGraph K r report).Adj],
        ∀ u ∈ A, K - q - 1 ≤ (detectionGraph K r report).degree u) ∧
      detectHonestWorkers (detectionGraph K r report) = none ∧
      2 * aspisMaxCorruptedCount K r trueGrad report = (2 * q).choose r := by
  classical
  have hAK : q ≤ (Finset.univ : Finset (Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hAK
  have hHcard : q ≤ (Finset.univ \ A : Finset (Fin K)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, hA]
    omega
  obtain ⟨D, hDH, hD⟩ := Finset.exists_subset_card_eq hHcard
  obtain ⟨distort, hdist⟩ := exists_distort_ne_of_pos hd trueGrad
  let report := fixedDisagreementAttack (r := r) trueGrad A D distort
  have hcons := fixedDisagreementAttack_honestConsistent (r := r) trueGrad A D distort
  have htwo := fixedDisagreementAttack_two_maxCliques
    hr hr3 hq trueGrad hA hDH hD hdist
  have hcard := fixedDisagreementAttack_card_corrupted
    hr hr3 hq trueGrad hA hDH hD hdist
  refine ⟨A, report, hA, hcons, fun u hu ↦ ?_, htwo.2.2.2, ?_⟩
  · have huM : u ∈ (Finset.univ \ D : Finset (Fin K)) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩
      exact Finset.disjoint_left.mp
        (Finset.disjoint_of_subset_right hDH disjoint_sdiff_self_right) hu
    have hsub : (Finset.univ \ D : Finset (Fin K)).erase u ⊆
        (detectionGraph K r report).neighborFinset u := by
      intro v hv
      rw [Finset.mem_erase] at hv
      rw [SimpleGraph.mem_neighborFinset]
      exact htwo.2.1.isClique huM hv.2 hv.1.symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem huM, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, hD, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle
  · rw [aspisMaxCorruptedCount, aspisMaxCorruptedFiles, htwo.2.2.2]
    exact hcard.2

/-- Upper bound on corrupted or omitted files when `detectHonestWorkers` finds a unique maximum
clique `M` (with `2 ≤ r` and `A.card ≤ q`): if `M = Finset.univ \ A`, then
`aspisMaxCorruptedCount = A.card.choose r ≤ q.choose r` (all active files are exact and only the
all-adversary subsets `A.powersetCard r` are omitted); if `M ≠ Finset.univ \ A`, then `1 ≤ q`,
`((Finset.univ \ A) \ M).card ≤ q - 1`, and `aspisMaxCorruptedCount ≤ (2 * q - 1).choose r`. -/
theorem repaired_theorem1_case1_bound {K r q d : ℕ} (hr2 : 2 ≤ r)
    {A : Finset (Fin K)} (hA : A.card ≤ q)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {M : Finset (Fin K)} (hdet : detectHonestWorkers (detectionGraph K r report) = some M) :
    (M = Finset.univ \ A →
        aspisMaxCorruptedCount K r trueGrad report = A.card.choose r ∧
          aspisMaxCorruptedCount K r trueGrad report ≤ q.choose r) ∧
      (M ≠ Finset.univ \ A →
        1 ≤ q ∧ ((Finset.univ \ A) \ M).card ≤ q - 1 ∧
          aspisMaxCorruptedCount K r trueGrad report ≤ (2 * q - 1).choose r) := by
  classical
  have huniq := detectHonestWorkers_eq_some_iff.mp hdet
  have hmax := huniq.1
  let H : Finset (Fin K) := Finset.univ \ A
  refine ⟨fun hMH ↦ ?_, fun hMne ↦ ?_⟩
  · subst hMH
    have hfiles : aspisMaxCorruptedFiles K r trueGrad report = A.powersetCard r := by
      rw [aspisMaxCorruptedFiles, hdet]
      ext S
      rw [Finset.mem_filter, mem_fileSubsets_iff, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSr, h_empty | ⟨u, hu, hne⟩⟩
        · refine ⟨fun v hv ↦ ?_, hSr⟩
          by_contra hvA
          have hvI : v ∈ S ∩ H :=
            Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩⟩
          rw [h_empty] at hvI
          exact Finset.notMem_empty v hvI
        · exfalso
          rw [Finset.mem_inter] at hu
          have hSH : (S ∩ (H \ A)).Nonempty :=
            ⟨u, Finset.mem_inter.mpr
              ⟨hu.1, Finset.mem_sdiff.mpr ⟨hu.2, (Finset.mem_sdiff.mp hu.2).2⟩⟩⟩
          exact hne (case1_worker_eq_true_of_honest_inter hr2 hcons hmax.isClique
            (mem_fileSubsets_iff.mpr hSr) hSH (Finset.mem_inter.mpr hu))
      · rintro ⟨hSA, hSr⟩
        refine ⟨hSr, Or.inl ?_⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_inter, Finset.mem_sdiff] at hv
        exact hv.2.2 (hSA hv.1)
    have hcnt : aspisMaxCorruptedCount K r trueGrad report = A.card.choose r := by
      rw [aspisMaxCorruptedCount, hfiles, Finset.card_powersetCard]
    exact ⟨hcnt, hcnt ▸ Nat.choose_le_choose r hA⟩
  · have hHnclq := honest_isNClique hr2 hcons
    have hlt : H.card < M.card := by
      by_contra! hle
      have hHmax : (detectionGraph K r report).IsMaximumClique H :=
        ⟨hHnclq.isClique, fun C hC ↦ (hmax.maximum C hC).trans hle⟩
      exact hMne (huniq.2 H hHmax).symm
    let D₁ : Finset (Fin K) := H \ M
    have hM_split : M.card = (M ∩ A).card + (M ∩ H).card := by
      have hdisj : Disjoint (M ∩ A) (M ∩ H) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_inter] at hv1 hv2
        exact (Finset.mem_sdiff.mp hv2.2).2 hv1.2
      have hunion : (M ∩ A) ∪ (M ∩ H) = M := by
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, H, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hH_split : H.card = (M ∩ H).card + D₁.card := by
      have hdisj : Disjoint (M ∩ H) D₁ := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_inter] at hv1
        rw [Finset.mem_sdiff] at hv2
        exact hv2.2 hv1.1
      have hunion : (M ∩ H) ∪ D₁ = H := by
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, D₁, Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hD₁lt : D₁.card < (M ∩ A).card := by omega
    have hMAle : (M ∩ A).card ≤ q := (Finset.card_le_card Finset.inter_subset_right).trans hA
    have hq1 : 1 ≤ q := by omega
    have hD₁le : D₁.card ≤ q - 1 := by omega
    refine ⟨hq1, hD₁le, ?_⟩
    have hsub_files : aspisMaxCorruptedFiles K r trueGrad report ⊆ (A ∪ D₁).powersetCard r := by
      rw [aspisMaxCorruptedFiles, hdet]
      intro S hS
      rw [Finset.mem_filter, mem_fileSubsets_iff] at hS
      rw [Finset.mem_powersetCard]
      have hnot_SH : ¬ (S ∩ (M \ A)).Nonempty := by
        rintro ⟨v, hv⟩
        rw [Finset.mem_inter, Finset.mem_sdiff] at hv
        rcases hS.2 with h_empty | ⟨u₁, hu₁, hne⟩
        · have hvM : v ∈ S ∩ M := Finset.mem_inter.mpr ⟨hv.1, hv.2.1⟩
          rw [h_empty] at hvM
          exact Finset.notMem_empty v hvM
        · exact hne (case1_worker_eq_true_of_honest_inter hr2 hcons hmax.isClique
            (mem_fileSubsets_iff.mpr hS.1)
            ⟨v, Finset.mem_inter.mpr ⟨hv.1, Finset.mem_sdiff.mpr hv.2⟩⟩ hu₁)
      refine ⟨fun v hvS ↦ ?_, hS.1⟩
      rw [Finset.mem_union]
      by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · refine Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩, ?_⟩)
        intro hvM
        exact hnot_SH ⟨v, Finset.mem_inter.mpr ⟨hvS, Finset.mem_sdiff.mpr ⟨hvM, hvA⟩⟩⟩
    have hcard_le : (A ∪ D₁).card ≤ 2 * q - 1 := by
      have hu := Finset.card_union_le A D₁
      omega
    rw [aspisMaxCorruptedCount]
    exact (Finset.card_le_card hsub_files).trans
      ((Finset.card_powersetCard r (A ∪ D₁)).symm ▸ Nat.choose_le_choose r hcard_le)

/-- Exact attainment for `repaired_theorem1_case1_bound` (`M ≠ Finset.univ \ A` branch) when
`2 ≤ r`, `1 ≤ q`, `r ≤ 2 * q - 1`, `2 * q < K`, and `0 < d`. -/
theorem repaired_theorem1_case1_attained {K r q d : ℕ}
    (hr2 : 2 ≤ r) (hq1 : 1 ≤ q) (hrq : r ≤ 2 * q - 1) (hK : 2 * q < K)
    (hd : 0 < d) (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) :
    ∃ (A : Finset (Fin K)) (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
      (M : Finset (Fin K)),
      A.card = q ∧ IsHonestConsistent K r A trueGrad report ∧
      (∀ [DecidableRel (detectionGraph K r report).Adj] (u : Fin K),
        K - q - 1 ≤ (detectionGraph K r report).degree u) ∧
      detectHonestWorkers (detectionGraph K r report) = some M ∧ M ≠ Finset.univ \ A ∧
      aspisMinCorruptedCount K r trueGrad report = (2 * q - 1).choose r ∧
      aspisMaxCorruptedCount K r trueGrad report = (2 * q - 1).choose r := by
  classical
  have hAK : q ≤ (Finset.univ : Finset (Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hAK
  have hHcard : q - 1 ≤ (Finset.univ \ A : Finset (Fin K)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, hA]
    omega
  obtain ⟨D, hDH, hD⟩ := Finset.exists_subset_card_eq hHcard
  obtain ⟨distort, hdist⟩ := exists_distort_ne_of_pos hd trueGrad
  let report := uniqueCliqueAttack trueGrad A D distort
  have hcons := uniqueCliqueAttack_honestConsistent (r := r) trueGrad A D distort
  have hspec := uniqueCliqueAttack_spec hr2 (by omega : q - 1 < q)
    (by omega : r ≤ q + (q - 1)) trueGrad hA hDH hD hdist
  have hMne : (Finset.univ \ D : Finset (Fin K)) ≠ Finset.univ \ A := by
    intro heq
    have hcard := congrArg Finset.card heq
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hD, hA] at hcard
    omega
  have hmin : aspisMinCorruptedCount K r trueGrad report = (2 * q - 1).choose r := by
    rw [hspec.2.2, show q + (q - 1) = 2 * q - 1 by omega]
  have hle_max : aspisMaxCorruptedCount K r trueGrad report ≤ (2 * q - 1).choose r :=
    ((repaired_theorem1_case1_bound hr2 hA.le hcons hspec.1).2 hMne).2.2
  have hge_max : (2 * q - 1).choose r ≤ aspisMaxCorruptedCount K r trueGrad report :=
    hmin ▸ aspisMinCorruptedCount_le_max K r trueGrad report
  exact ⟨A, report, Finset.univ \ D, hA, hcons, hspec.2.1, hspec.1, hMne, hmin,
    le_antisymm hle_max hge_max⟩

/-- Unconditional optimality when `q < (r + 1) / 2` (with `Odd r`, `3 ≤ r`, and
`A.card ≤ q`): across BOTH Case 1 and Case 2 with zero degree restrictions,
`aspisMaxCorruptedCount = 0` and `(2 * q).choose r = 0`. -/
theorem repaired_theorem1_small_q {K r q d : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hq : q < (r + 1) / 2)
    {A : Finset (Fin K)} (hA : A.card ≤ q)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) :
    aspisMaxCorruptedCount K r trueGrad report = 0 ∧ (2 * q).choose r = 0 := by
  classical
  have hr2 : 2 ≤ r := by omega
  have h2qr : 2 * q < r := by
    obtain ⟨m, rfl⟩ := hr
    omega
  refine ⟨?_, Nat.choose_eq_zero_of_lt h2qr⟩
  rcases hdet : detectHonestWorkers (detectionGraph K r report) with _ | M
  · rw [aspisMaxCorruptedCount, aspisMaxCorruptedFiles, hdet, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_case2CorruptedFiles_iff] at hS
    have hlt : (S ∩ A).card < majorityThreshold r :=
      ((Finset.card_le_card Finset.inter_subset_right).trans hA).trans_lt hq
    exact hS.2 (majorityVote_eq_true_of_lt hr hcons (mem_fileSubsets_iff.mpr hS.1) hlt)
  · have hbound := repaired_theorem1_case1_bound hr2 hA hcons hdet
    by_cases hMH : M = Finset.univ \ A
    · have hle := (hbound.1 hMH).2
      have hzero : q.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega
    · obtain ⟨_, _, hle⟩ := hbound.2 hMH
      have hzero : (2 * q - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega

private noncomputable def activeAdvFilesWithLow (K r : ℕ) (A Alow : Finset (Fin K))
    (D : Fin K → Finset (Fin K)) (j : ℕ) : Finset (Finset (Fin K)) := by
  classical
  exact (fileSubsets K r).filter fun S ↦
    ∃ A' ⊆ A ∩ S, A'.card = j ∧ (A' ∩ Alow).Nonempty ∧ ∀ v ∈ S \ A', ∀ i ∈ A', v ∈ D i

private lemma mem_activeAdvFilesWithLow_iff {K r : ℕ} {A Alow : Finset (Fin K)}
    {D : Fin K → Finset (Fin K)} {j : ℕ} {S : Finset (Fin K)} :
    S ∈ activeAdvFilesWithLow K r A Alow D j ↔
      S.card = r ∧
        ∃ A' ⊆ A ∩ S, A'.card = j ∧ (A' ∩ Alow).Nonempty ∧ ∀ v ∈ S \ A', ∀ i ∈ A', v ∈ D i := by
  classical
  simp [activeAdvFilesWithLow]

private lemma card_activeAdvFilesWithLow_le {K r : ℕ} (A Alow : Finset (Fin K))
    (D : Fin K → Finset (Fin K)) {q j : ℕ} (hA : A.card ≤ q)
    (hD : ∀ i ∈ Alow, (D i).card ≤ q) :
    (activeAdvFilesWithLow K r A Alow D j).card ≤ q.choose j * q.choose (r - j) := by
  classical
  by_cases hjr : j ≤ r
  · let fiber : Finset (Fin K) → Finset (Finset (Fin K)) := fun A' ↦
      (fileSubsets K r).filter fun S ↦ A' ⊆ S ∧ ∀ v ∈ S \ A', ∀ i ∈ A', v ∈ D i
    let powJ := (A.powersetCard j).filter fun A' ↦ (A' ∩ Alow).Nonempty
    have hsub : activeAdvFilesWithLow K r A Alow D j ⊆ powJ.biUnion fiber := by
      intro S hS
      rw [mem_activeAdvFilesWithLow_iff] at hS
      obtain ⟨hSr, A', hA'sub, hA'card, hA'low, hmemD⟩ := hS
      rw [Finset.mem_biUnion]
      refine ⟨A', Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hA'sub.trans Finset.inter_subset_left, hA'card⟩, hA'low⟩,
        ?_⟩
      exact Finset.mem_filter.mpr
        ⟨mem_fileSubsets_iff.mpr hSr, hA'sub.trans Finset.inter_subset_right, hmemD⟩
    have hle1 : (activeAdvFilesWithLow K r A Alow D j).card ≤
        ∑ A' ∈ powJ, (fiber A').card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∀ A' ∈ powJ, (fiber A').card ≤ q.choose (r - j) := by
      intro A' hA'
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA'
      obtain ⟨i₀, hi₀⟩ := hA'.2
      rw [Finset.mem_inter] at hi₀
      let C : Finset (Fin K) := Finset.univ.filter fun v ↦ ∀ i ∈ A', v ∈ D i
      have hCsub : C ⊆ D i₀ := fun v hv ↦ (Finset.mem_filter.mp hv).2 i₀ hi₀.1
      have hCcard : C.card ≤ q := (Finset.card_le_card hCsub).trans (hD i₀ hi₀.2)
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
          · rw [Finset.card_sdiff_of_subset hS.2.1, hS.1, hA'.1.2]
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
      (activeAdvFilesWithLow K r A Alow D j).card
        ≤ ∑ A' ∈ powJ, (fiber A').card := hle1
      _ ≤ ∑ _A' ∈ powJ, q.choose (r - j) := Finset.sum_le_sum fun A' hA' ↦ hle2 A' hA'
      _ = powJ.card * q.choose (r - j) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (A.powersetCard j).card * q.choose (r - j) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = A.card.choose j * q.choose (r - j) := by rw [Finset.card_powersetCard]
      _ ≤ q.choose j * q.choose (r - j) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_choose j hA)
  · have hempty : activeAdvFilesWithLow K r A Alow D j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rw [mem_activeAdvFilesWithLow_iff] at hS
      obtain ⟨hSr, A', hA'sub, hA'card, _⟩ := hS
      have hle : j ≤ r := by
        rw [← hA'card, ← hSr]
        exact Finset.card_le_card (hA'sub.trans Finset.inter_subset_right)
      exact hjr hle
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Unconditional universal upper bound on `aspisMaxCorruptedCount` across ALL adversarial
strategies (both Case 1 and Case 2, with zero degree restrictions). -/
theorem repaired_theorem1_universal_bound {K r q d : ℕ}
    (hr : Odd r) (hr3 : 3 ≤ r) (hK : 2 * q < K)
    {A : Finset (Fin K)} (hA : A.card ≤ q)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) :
    aspisMaxCorruptedCount K r trueGrad report ≤
      max ((2 * q - 1).choose r)
        ((2 * q).choose r / 2 +
          ∑ j ∈ Finset.Icc ((r + 1) / 2) r,
            (q - 1).choose j * (K - (q - 1)).choose (r - j)) := by
  classical
  let G := detectionGraph K r report
  rcases hdet : detectHonestWorkers G with _ | M
  · refine le_trans ?_ (le_max_right _ _)
    rw [aspisMaxCorruptedCount, aspisMaxCorruptedFiles, hdet]
    let Bhigh : Finset (Fin K) := A.filter fun u ↦ G.degree u < K - q - 1
    let Alow : Finset (Fin K) := A \ Bhigh
    let H : Finset (Fin K) := Finset.univ \ A
    have hBhigh_ne : Bhigh ≠ A := by
      intro heq
      obtain ⟨M₁, M₂, hM₁, hM₂, hne⟩ := detectHonestWorkers_eq_none_iff.mp hdet
      have hM₁sub : M₁ ⊆ H := by
        intro u hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huA ↦ ?_⟩
        have huB : u ∈ Bhigh := heq ▸ huA
        have hdeg := (Finset.mem_filter.mp huB).2
        have hdeg_lt : G.degree u < K - A.card - 1 := by omega
        exact (mem_adversaries_of_degree_lt (by omega) hcons hdeg_lt).2 M₁ hM₁ hu
      have hM₂sub : M₂ ⊆ H := by
        intro u hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huA ↦ ?_⟩
        have huB : u ∈ Bhigh := heq ▸ huA
        have hdeg := (Finset.mem_filter.mp huB).2
        have hdeg_lt : G.degree u < K - A.card - 1 := by omega
        exact (mem_adversaries_of_degree_lt (by omega) hcons hdeg_lt).2 M₂ hM₂ hu
      have hHnclq := honest_isNClique (by omega) hcons
      have hM₁eq : M₁ = H := Finset.eq_of_subset_of_card_le hM₁sub
        (hHnclq.card_eq ▸ hM₁.maximum H hHnclq.isClique)
      have hM₂eq : M₂ = H := Finset.eq_of_subset_of_card_le hM₂sub
        (hHnclq.card_eq ▸ hM₂.maximum H hHnclq.isClique)
      exact hne (hM₁eq.trans hM₂eq.symm)
    have hBhigh_lt : Bhigh.card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hBhigh_ne⟩)
    have hBhigh_le : Bhigh.card ≤ q - 1 := by omega
    have hrem : q - 1 - Bhigh.card ≤ (Finset.univ \ Bhigh : Finset (Fin K)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bhigh), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨Bext, hBext_sub, hBext_card⟩ := Finset.exists_subset_card_eq hrem
    let Bstar : Finset (Fin K) := Bhigh ∪ Bext
    have hdisjB : Disjoint Bhigh Bext :=
      Finset.disjoint_of_subset_right hBext_sub disjoint_sdiff_self_right
    have hBstar_card : Bstar.card = q - 1 := by
      rw [Finset.card_union_of_disjoint hdisjB, hBext_card]
      omega
    let D : Fin K → Finset (Fin K) := disagreementSet K r report
    have hD_low : ∀ i ∈ Alow, (D i).card ≤ q := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_filter] at hi
      have hdeg : K - q - 1 ≤ G.degree i := by
        by_contra! hlt
        exact hi.2 ⟨hi.1, hlt⟩
      exact (le_degree_iff_card_disagreementSet_le report (by omega) i).mp hdeg
    let F_low := (Finset.Icc ((r + 1) / 2) r).biUnion fun j ↦
      activeAdvFilesWithLow K r A Alow D j
    let F_high := (Finset.Icc ((r + 1) / 2) r).biUnion fun j ↦
      ((Finset.univ : Finset (Fin K)).powersetCard r).filter fun S ↦ (S ∩ Bstar).card = j
    have hsub_union : case2CorruptedFiles K r trueGrad report ⊆ F_low ∪ F_high := by
      intro S hS
      rw [mem_case2CorruptedFiles_iff] at hS
      have hSmem : S ∈ fileSubsets K r := mem_fileSubsets_iff.mpr hS.1
      have hge := card_adv_distort_ge_of_majorityVote_ne hr hcons hSmem hS.2
      let Adist := S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S
      rw [Finset.mem_union]
      by_cases hlow : (Adist ∩ Alow).Nonempty
      · left
        rw [Finset.mem_biUnion]
        refine ⟨Adist.card, Finset.mem_Icc.mpr ⟨hge, ?_⟩, ?_⟩
        · rw [← hS.1]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        · rw [mem_activeAdvFilesWithLow_iff]
          refine ⟨hS.1, Adist, fun u hu ↦ ?_, rfl, hlow,
            fun v hv i hi ↦ ?_⟩
          · rw [Finset.mem_filter] at hu
            exact Finset.mem_inter.mpr ⟨hu.2.1, hu.1⟩
          · rw [Finset.mem_sdiff] at hv
            rw [Finset.mem_filter] at hi hv
            have hvi : v ≠ i := fun heq ↦ hv.2 ⟨hv.1, heq ▸ hi.2.1, heq ▸ hi.2.2⟩
            have hv_true : report S v = trueGrad S := by
              by_cases hvA : v ∈ A
              · exact not_ne_iff.mp fun hne ↦ hv.2 ⟨hv.1, hvA, hne⟩
              · exact hcons S hSmem v hv.1 hvA
            have hnot_adj : ¬ G.Adj i v := by
              rw [detectionGraph_adj_iff (by omega), not_and, not_forall]
              intro _
              push Not
              refine ⟨S, mem_commonFiles_iff.mpr ⟨hS.1, hi.1, hv.1⟩, ?_⟩
              rw [hv_true]
              exact hi.2.2
            exact (mem_disagreementSet_iff report).mpr ⟨hvi, hnot_adj⟩
      · right
        rw [Finset.not_nonempty_iff_eq_empty] at hlow
        have hAdist_sub : Adist ⊆ S ∩ Bstar := by
          intro u hu
          have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have huA : u ∈ A := (Finset.mem_filter.mp hu).2.1
          have huB : u ∈ Bhigh := by
            by_contra huB
            have huI : u ∈ Adist ∩ Alow :=
              Finset.mem_inter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨huA, huB⟩⟩
            rw [hlow] at huI
            exact Finset.notMem_empty u huI
          exact Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left Bext huB⟩
        have hle_j : (r + 1) / 2 ≤ (S ∩ Bstar).card :=
          hge.trans (Finset.card_le_card hAdist_sub)
        have hjr : (S ∩ Bstar).card ≤ r :=
          hS.1 ▸ Finset.card_le_card Finset.inter_subset_left
        rw [Finset.mem_biUnion]
        exact ⟨(S ∩ Bstar).card, Finset.mem_Icc.mpr ⟨hle_j, hjr⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.1⟩, rfl⟩⟩
    have hlow_card : F_low.card ≤ (2 * q).choose r / 2 := by
      have hbi : F_low.card ≤
          ∑ j ∈ Finset.Icc ((r + 1) / 2) r, (activeAdvFilesWithLow K r A Alow D j).card :=
        Finset.card_biUnion_le
      have hsum : ∑ j ∈ Finset.Icc ((r + 1) / 2) r, (activeAdvFilesWithLow K r A Alow D j).card ≤
          ∑ j ∈ Finset.Icc ((r + 1) / 2) r, q.choose j * q.choose (r - j) :=
        Finset.sum_le_sum fun j _ ↦ card_activeAdvFilesWithLow_le A Alow D hA hD_low
      have hid := two_mul_sum_Icc_choose_mul_choose q r hr
      omega
    have hhigh_card : F_high.card ≤
        ∑ j ∈ Finset.Icc ((r + 1) / 2) r, (q - 1).choose j * (K - (q - 1)).choose (r - j) := by
      have hbi : F_high.card ≤ ∑ j ∈ Finset.Icc ((r + 1) / 2) r,
          (((Finset.univ : Finset (Fin K)).powersetCard r).filter
            fun S ↦ (S ∩ Bstar).card = j).card :=
        Finset.card_biUnion_le
      refine hbi.trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
      rw [Finset.card_filter_powersetCard_card_inter Finset.univ Bstar hjr]
      have hinter : (Finset.univ : Finset (Fin K)) ∩ Bstar = Bstar := Finset.univ_inter Bstar
      have hsdiff : ((Finset.univ : Finset (Fin K)) \ Bstar).card = K - (q - 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bstar), Finset.card_univ,
          Fintype.card_fin, hBstar_card]
      rw [hinter, hsdiff, hBstar_card]
    have hcard_u : (case2CorruptedFiles K r trueGrad report).card ≤ F_low.card + F_high.card :=
      (Finset.card_le_card hsub_union).trans (Finset.card_union_le F_low F_high)
    dsimp only
    omega
  · refine le_trans ?_ (le_max_left _ _)
    have hbound := repaired_theorem1_case1_bound (by omega) hA hcons hdet
    by_cases hMH : M = Finset.univ \ A
    · have hle := (hbound.1 hMH).2
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)] at hle
        omega
      · exact hle.trans (Nat.choose_le_choose r (by omega : q ≤ 2 * q - 1))
    · exact (hbound.2 hMH).2.2

end Papers.arxiv_2108_02416
