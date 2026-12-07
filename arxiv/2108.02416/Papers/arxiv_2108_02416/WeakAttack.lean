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

import Mathlib.Tactic.NormNum

/-!
# Aspis Guarantees Under Weak Adversarial Strategies

This module formalizes the weak adversarial strategy analysis of Aspis
(`arXiv:2108.02416v3`, Section 4.1 and Figure 2(a)):

1. **Weak attack model (`IsWeakAttack`)**: Every adversarial worker $u \in A$ adheres to honest
   reporting on non-adversaries (`IsHonestConsistent`) and disagrees with every honest worker
   $h \notin A$ on at least one shared file (for instance, by distorting every assigned file
   containing at least one honest worker, or all assigned files).
2. **Graph & detection guarantees**: When $2 \le r \le K$ and $|A| = q < K / 2$:
   - No edge connects $A$ and $H = \mathcal{U} \setminus A$ in `detectionGraph`.
   - Every adversary $u \in A$ has degree $\le q - 1 < K - q - 1$.
   - The honest worker set $H$ is the unique maximum clique of `detectionGraph`, so
     `detectHonestWorkers` succeeds and recovers $H$ (and $A = \mathcal{U} \setminus H$) exactly.
   - Every file containing at least one honest worker is recovered with its exact true gradient,
     the remaining compromised files are precisely the $r$-subsets of $A$, and their count is
     $c^{(q)} = \binom{q}{r}$ (distortion $\epsilon = \binom{q}{r} / \binom{K}{r}$).
3. **Concrete Figure 2(a) witness**: Full verification on $(K, q, r) = (7, 3, 3)$ with
   $A = \{0, 1, 2\}$, $H = \{3, 4, 5, 6\}$, unique maximum clique $H$ of size $4$, and
   $c^{(3)} = 1$, $\epsilon = 1 / 35$.

## Main declarations

- `Papers.arxiv_2108_02416.IsWeakAttack`,
  `Papers.arxiv_2108_02416.isWeakAttack_of_distort_honest_files`,
  `Papers.arxiv_2108_02416.isWeakAttack_of_distort_all_files`: weak attack specification.
- `Papers.arxiv_2108_02416.weakAttack_not_adj_honest`,
  `Papers.arxiv_2108_02416.weakAttack_degree_adv_le`,
  `Papers.arxiv_2108_02416.weakAttack_degree_adv_lt`: graph separation and degree bounds.
- `Papers.arxiv_2108_02416.weakAttack_unique_maxClique`,
  `Papers.arxiv_2108_02416.weakAttack_detection_succeeds`: unique maximum clique and detection.
- `Papers.arxiv_2108_02416.weakAttack_corruptedFiles_eq`,
  `Papers.arxiv_2108_02416.weakAttack_card_corruptedFiles`,
  `Papers.arxiv_2108_02416.weakAttack_distortion_fraction`: exact corrupted file count
  $\binom{q}{r}$ and distortion fraction $\binom{q}{r} / \binom{K}{r}$.
- `Papers.arxiv_2108_02416.weakAttack_witness_K7_q3_r3`: Figure 2(a) witness.

## Source correspondence

From `mlsys_2022.tex` (`arXiv:2108.02416v3`):

- Section 4.1: `IsWeakAttack`,
  `isWeakAttack_of_distort_honest_files`, `isWeakAttack_of_distort_all_files`,
  `weakAttack_not_adj_honest`, `weakAttack_degree_adv_le`, `weakAttack_degree_adv_lt`,
  `weakAttack_unique_maxClique`, `weakAttack_detection_succeeds`,
  `weakAttack_corruptedFiles_eq`, `weakAttack_card_corruptedFiles`,
  `weakAttack_distortion_fraction`.
- Figure 2(a): `weakAttack_witness_K7_q3_r3`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2108_02416

/-! ### Weak adversarial strategy specification (Section 4.1) -/

/-- Weak adversarial strategy predicate: honest workers report `trueGrad`, and every adversary
`u ∈ A` disagrees with every honest worker `h ∉ A` on at least one shared file. -/
@[expose, nolint defsWithUnderscore] def IsWeakAttack (K r : ℕ) {d : ℕ} (A : Finset (Fin K))
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsHonestConsistent K r A trueGrad report ∧
    ∀ u ∈ A, ∀ h ∉ A, ∃ S ∈ commonFiles K r u h, report S u ≠ trueGrad S

/-- Definitional unfolding of `IsWeakAttack`. -/
theorem isWeakAttack_def (K r : ℕ) {d : ℕ} (A : Finset (Fin K))
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    IsWeakAttack K r A trueGrad report ↔
      IsHonestConsistent K r A trueGrad report ∧
        ∀ u ∈ A, ∀ h ∉ A, ∃ S ∈ commonFiles K r u h, report S u ≠ trueGrad S :=
  Iff.rfl

/-- Any strategy in which every adversary `u ∈ A` distorts every assigned file containing at least
one honest worker satisfies `IsWeakAttack` when `2 ≤ r ≤ K`. -/
theorem isWeakAttack_of_distort_honest_files {K r d : ℕ} (hr : 2 ≤ r) (hrK : r ≤ K)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    (hdist : ∀ u ∈ A, ∀ S ∈ workerFiles K r u, (∃ h ∉ A, h ∈ S) → report S u ≠ trueGrad S) :
    IsWeakAttack K r A trueGrad report := by
  refine ⟨hcons, fun u hu h hh ↦ ?_⟩
  have huv : u ≠ h := fun heq ↦ hh (heq ▸ hu)
  obtain ⟨S, hS⟩ := commonFiles_nonempty_of_ne hr hrK huv
  rw [mem_commonFiles_iff] at hS
  have hSu : S ∈ workerFiles K r u := mem_workerFiles_iff.mpr ⟨hS.1, hS.2.1⟩
  exact ⟨S, mem_commonFiles_iff.mpr hS, hdist u hu S hSu ⟨h, hh, hS.2.2⟩⟩

/-- In particular, if every adversary `u ∈ A` distorts every file in `workerFiles K r u`, then
`IsWeakAttack` holds when `2 ≤ r ≤ K`. -/
theorem isWeakAttack_of_distort_all_files {K r d : ℕ} (hr : 2 ≤ r) (hrK : r ≤ K)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    (hdist : ∀ u ∈ A, ∀ S ∈ workerFiles K r u, report S u ≠ trueGrad S) :
    IsWeakAttack K r A trueGrad report :=
  isWeakAttack_of_distort_honest_files hr hrK hcons fun u hu S hS _ ↦ hdist u hu S hS

/-! ### Graph structure, unique maximum clique, and distortion under weak attacks -/

/-- Under a weak attack, no edge connects an adversarial worker `u ∈ A` and an honest worker
`h ∉ A` in `detectionGraph K r report` when `2 ≤ r`. -/
theorem weakAttack_not_adj_honest {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report)
    {u h : Fin K} (hu : u ∈ A) (hh : h ∉ A) :
    ¬ (detectionGraph K r report).Adj u h := by
  rw [detectionGraph_adj_iff hr, not_and, not_forall]
  intro _
  push Not
  obtain ⟨S, hS, hne⟩ := hweak.2 u hu h hh
  refine ⟨S, hS, ?_⟩
  rw [mem_commonFiles_iff] at hS
  rw [hweak.1 S (mem_fileSubsets_iff.mpr hS.1) h hS.2.2 hh]
  exact hne

/-- Under a weak attack with `A.card = q` and `2 ≤ r`, every adversary `u ∈ A` has degree at
most `q - 1` in `detectionGraph K r report`. -/
theorem weakAttack_degree_adv_le {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    [DecidableRel (detectionGraph K r report).Adj]
    (hweak : IsWeakAttack K r A trueGrad report) {u : Fin K} (hu : u ∈ A) :
    (detectionGraph K r report).degree u ≤ q - 1 := by
  have hsub : (detectionGraph K r report).neighborFinset u ⊆ A.erase u := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    refine Finset.mem_erase.mpr ⟨hv.ne.symm, ?_⟩
    by_contra hvA
    exact weakAttack_not_adj_honest hr hweak hu hvA hv
  have hcard := Finset.card_le_card hsub
  rwa [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, hA] at hcard

/-- Under a weak attack with `1 ≤ q`, `2 ≤ r`, and `2 * q < K`, every adversary `u ∈ A` has
degree strictly less than `K - q - 1`. -/
theorem weakAttack_degree_adv_lt {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hq1 : 1 ≤ q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    [DecidableRel (detectionGraph K r report).Adj]
    (hweak : IsWeakAttack K r A trueGrad report) {u : Fin K} (hu : u ∈ A) :
    (detectionGraph K r report).degree u < K - q - 1 := by
  have hle := weakAttack_degree_adv_le hr hA hweak hu
  omega

/-- Under a weak attack with `A.card = q < K / 2` and `2 ≤ r`, the honest worker set
`Finset.univ \ A` is the unique maximum clique of `detectionGraph K r report`. -/
theorem weakAttack_unique_maxClique {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report) :
    HasUniqueMaxClique (detectionGraph K r report) (Finset.univ \ A) := by
  let G := detectionGraph K r report
  let H : Finset (Fin K) := Finset.univ \ A
  have hHnclq : G.IsNClique (K - q) H := hA ▸ honest_isNClique hr hweak.1
  have hclique_bound : ∀ C : Finset (Fin K), G.IsClique (C : Set (Fin K)) →
      C ⊆ H ∨ C.card ≤ q := by
    intro C hC
    by_cases hCA : (C ∩ A).Nonempty
    · right
      obtain ⟨u, hu⟩ := hCA
      rw [Finset.mem_inter] at hu
      have hsub : C ⊆ A := by
        intro v hv
        by_contra hvA
        rcases eq_or_ne u v with rfl | huv
        · exact hvA hu.2
        · exact weakAttack_not_adj_honest hr hweak hu.2 hvA (hC hu.1 hv huv)
      exact (Finset.card_le_card hsub).trans hA.le
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hCA
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvA ↦ ?_⟩
      have hvI : v ∈ C ∩ A := Finset.mem_inter.mpr ⟨hv, hvA⟩
      rw [hCA] at hvI
      exact Finset.notMem_empty v hvI
  have hHmax : G.IsMaximumClique H := by
    refine ⟨hHnclq.isClique, fun C hC ↦ ?_⟩
    rw [hHnclq.card_eq]
    rcases hclique_bound C hC with hsub | hle
    · exact (Finset.card_le_card hsub).trans hHnclq.card_eq.le
    · omega
  refine ⟨hHmax, fun M hM ↦ ?_⟩
  rcases hclique_bound M hM.isClique with hsub | hle
  · exact Finset.eq_of_subset_of_card_le hsub (hM.maximum H hHnclq.isClique)
  · have hcard := hM.maximum H hHnclq.isClique
    rw [hHnclq.card_eq] at hcard
    omega

/-- Under a weak attack with `A.card = q < K / 2` and `2 ≤ r`, `detectHonestWorkers` succeeds
and returns `some (Finset.univ \ A)`. -/
theorem weakAttack_detection_succeeds {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report) :
    detectHonestWorkers (detectionGraph K r report) = some (Finset.univ \ A) :=
  detectHonestWorkers_eq_some_iff.mpr (weakAttack_unique_maxClique hr hA hK hweak)

/-- Under a weak attack, every file intersecting `H = Finset.univ \ A` is recovered with exact
true gradient, and the compromised/unrecovered files `fileSubsets K r \ case1ActiveFiles K r H`
are precisely `A.powersetCard r` (the `r`-subsets consisting exclusively of adversaries). -/
theorem weakAttack_corruptedFiles_eq {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report) :
    (∀ S ∈ case1ActiveFiles K r (Finset.univ \ A),
        case1FileGradient report S (Finset.univ \ A) = trueGrad S) ∧
      (fileSubsets K r \ case1ActiveFiles K r (Finset.univ \ A) = A.powersetCard r) := by
  let H : Finset (Fin K) := Finset.univ \ A
  have hmax := (weakAttack_unique_maxClique hr hA hK hweak).1
  have hex := case1_exact_of_subset_honest hr hweak.1 hmax.isClique Subset.rfl
  refine ⟨hex.1, ?_⟩
  rw [hex.2]
  ext S
  simp only [Finset.mem_filter, mem_fileSubsets_iff, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact ⟨fun ⟨hSr, hSA⟩ ↦ ⟨hSA, hSr⟩, fun ⟨hSA, hSr⟩ ↦ ⟨hSr, hSA⟩⟩

/-- Exact count of compromised files under a weak attack: `c^{(q)} = q.choose r` (which is `0`
when `q < r`). -/
theorem weakAttack_card_corruptedFiles {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report) :
    (fileSubsets K r \ case1ActiveFiles K r (Finset.univ \ A)).card = q.choose r := by
  rw [(weakAttack_corruptedFiles_eq hr hA hK hweak).2, Finset.card_powersetCard, hA]

/-- Exact distortion fraction `ε = c^{(q)} / f = (q.choose r : ℚ) / (K.choose r : ℚ)` under a
weak attack. -/
theorem weakAttack_distortion_fraction {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {q : ℕ} (hA : A.card = q) (hK : 2 * q < K)
    {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hweak : IsWeakAttack K r A trueGrad report) :
    ((fileSubsets K r \ case1ActiveFiles K r (Finset.univ \ A)).card : ℚ) /
        ((fileSubsets K r).card : ℚ) =
      (q.choose r : ℚ) / (K.choose r : ℚ) := by
  rw [weakAttack_card_corruptedFiles hr hA hK hweak, card_fileSubsets]

/-! ### Concrete Figure 2(a) witness (`K = 7, q = 3, r = 3`) -/

/-- Constructive weak-attack witness on `(K, q, r, d) = (7, 3, 3, 1)` with adversarial set
`A = {0, 1, 2}` and honest set `H = {3, 4, 5, 6}`: `detectHonestWorkers` recovers `H` as the
unique maximum clique of size `4`, with `1` corrupted file and distortion fraction `1 / 35`. -/
theorem weakAttack_witness_K7_q3_r3 :
    let A : Finset (Fin 7) := {0, 1, 2}
    let trueGrad : Finset (Fin 7) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let report : Finset (Fin 7) → Fin 7 → EuclideanSpace ℝ (Fin 1) :=
      fun _ u ↦ if u ∈ A then EuclideanSpace.single 0 1 else 0
    IsWeakAttack 7 3 A trueGrad report ∧
      detectHonestWorkers (detectionGraph 7 3 report) = some (Finset.univ \ A) ∧
      (fileSubsets 7 3 \ case1ActiveFiles 7 3 (Finset.univ \ A)).card = 1 ∧
      ((fileSubsets 7 3 \ case1ActiveFiles 7 3 (Finset.univ \ A)).card : ℚ) /
          ((fileSubsets 7 3).card : ℚ) = 1 / 35 := by
  intro A trueGrad report
  have hne10 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp at h0
  have hcons : IsHonestConsistent 7 3 A trueGrad report := by
    intro S _ u _ huA
    simp [report, trueGrad, huA]
  have hweak : IsWeakAttack 7 3 A trueGrad report :=
    isWeakAttack_of_distort_all_files (by omega) (by omega) hcons fun u hu S _ ↦ by
      simp [report, trueGrad, hu, hne10]
  have hA : A.card = 3 := by decide
  refine ⟨hweak, weakAttack_detection_succeeds (by omega) hA (by omega) hweak, ?_, ?_⟩
  · rw [weakAttack_card_corruptedFiles (by omega) hA (by omega) hweak]
    norm_num
  · rw [weakAttack_distortion_fraction (by omega) hA (by omega) hweak]
    have h35 : Nat.choose 7 3 = 35 := by decide
    rw [h35]
    norm_num

end Papers.arxiv_2108_02416
