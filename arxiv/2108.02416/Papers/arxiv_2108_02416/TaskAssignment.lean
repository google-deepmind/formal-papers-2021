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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-!
# Aspis Subset-Based Task Assignment and Distributed SGD Formulation

This module formalizes the distributed training setup and subset-based task assignment policy of
Aspis (`arXiv:2108.02416v3`, Sections 2 and 3):

1. **Subset-based task assignment**: Given $K$ workers (`Fin K`) and redundancy $r$, each mini-batch
   is partitioned into $f = \binom{K}{r}$ disjoint files indexed bijectively by the $r$-subsets
   `fileSubsets K r` of `Finset.univ`. Each worker $u$ is assigned `workerFiles K r u` of size
   $l = \binom{K - 1}{r - 1}$ (satisfying $K \cdot l = r \cdot f$), and every pair of distinct
   workers $u \ne v$ jointly processes `commonFiles K r u v` of size $\binom{K - 2}{r - 2}$.
2. **Distributed mini-batch SGD**: Per-sample losses on `EuclideanSpace ℝ (Fin d)`, empirical risk,
   per-file true gradient sums `trueFileGradient` via Mathlib's `gradient`, vanilla mini-batch SGD
   updates `vanillaSgdStep`, and additivity of file gradients across partitioned batches.
3. **Concrete example**: Exact verification of $(K, f, l, r) = (7, 35, 15, 3)$ and pairwise
   overlap $5$.

## Main declarations

- `Papers.arxiv_2108_02416.fileSubsets`: $r$-element subsets of `Fin K` indexing the files.
- `Papers.arxiv_2108_02416.workerFiles`, `Papers.arxiv_2108_02416.card_workerFiles`,
  `Papers.arxiv_2108_02416.mul_card_workerFiles_eq`: worker task sets and computation load.
- `Papers.arxiv_2108_02416.commonFiles`, `Papers.arxiv_2108_02416.card_commonFiles_of_ne`,
  `Papers.arxiv_2108_02416.commonFiles_nonempty_of_ne`: pairwise shared files and overlap count.
- `Papers.arxiv_2108_02416.empiricalLoss`, `Papers.arxiv_2108_02416.trueFileGradient`,
  `Papers.arxiv_2108_02416.vanillaSgdStep`, `Papers.arxiv_2108_02416.sum_trueFileGradient_eq`:
  mini-batch SGD formulation on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2108_02416.example_K7_r3`: $(K, r) = (7, 3)$ task assignment parameters.

## Source correspondence

From `mlsys_2022.tex` (`arXiv:2108.02416v3`):

- Section 2 (Eq. (1)): `empiricalLoss`, `trueFileGradient`, `vanillaSgdStep`,
  `sum_trueFileGradient_eq`, `vanillaSgdStep_eq_fileGradients`.
- Section 3 (Algorithm 2): `fileSubsets`, `card_fileSubsets`, `workerFiles`, `card_workerFiles`,
  `mul_card_workerFiles_eq`.
- Example 1: `example_K7_r3`.
- Remark 1 (pairwise overlap $\binom{K - 2}{r - 2}$): `commonFiles`, `card_commonFiles_of_ne`,
  `commonFiles_nonempty_of_ne`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2108_02416

/-! ### Subset-based task assignment (Section 3, Algorithm 2) -/

/-- Canonical set of `r`-element subsets of workers `Fin K` indexing the `f = K.choose r` files
in the Aspis subset-based task assignment. -/
@[expose, nolint defsWithUnderscore]
def fileSubsets (K r : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard r

/-- Definitional unfolding of `fileSubsets`. -/
theorem fileSubsets_def (K r : ℕ) :
    fileSubsets K r = (Finset.univ : Finset (Fin K)).powersetCard r :=
  rfl

@[simp, grind =]
theorem mem_fileSubsets_iff {K r : ℕ} {S : Finset (Fin K)} :
    S ∈ fileSubsets K r ↔ S.card = r := by
  simp [fileSubsets]

/-- Total number of files `f = K.choose r` in a batch under Aspis task assignment. -/
@[simp]
theorem card_fileSubsets (K r : ℕ) : (fileSubsets K r).card = K.choose r := by
  simp [fileSubsets]

/-- Set of files `𝒩(U_u)` assigned to worker `u : Fin K`, consisting of all `r`-subsets of
workers containing `u`. -/
@[expose, nolint defsWithUnderscore]
def workerFiles (K r : ℕ) (u : Fin K) : Finset (Finset (Fin K)) :=
  (fileSubsets K r).filter (u ∈ ·)

/-- Definitional unfolding of `workerFiles`. -/
theorem workerFiles_def (K r : ℕ) (u : Fin K) :
    workerFiles K r u = (fileSubsets K r).filter (u ∈ ·) :=
  rfl

@[grind =]
theorem mem_workerFiles_iff {K r : ℕ} {u : Fin K} {S : Finset (Fin K)} :
    S ∈ workerFiles K r u ↔ S.card = r ∧ u ∈ S := by
  simp [workerFiles]

/-- Number of files assigned to each worker when redundancy is `m + 1`: `(K - 1).choose m`. -/
theorem card_workerFiles_succ (K m : ℕ) (u : Fin K) :
    (workerFiles K (m + 1) u).card = (K - 1).choose m := by
  have hbij : (workerFiles K (m + 1) u).card =
      (((Finset.univ : Finset (Fin K)).erase u).powersetCard m).card := by
    refine Finset.card_nbij' (fun S ↦ S.erase u) (fun T ↦ insert u T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, mem_workerFiles_iff, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase u (Finset.subset_univ S),
        Finset.card_erase_of_mem hS.2 ▸ hS.1 ▸ Nat.add_sub_cancel m 1⟩
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard, mem_workerFiles_iff] at hT ⊢
      have huT : u ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      exact ⟨by rw [Finset.card_insert_of_notMem huT, hT.2], Finset.mem_insert_self u T⟩
    · intro S hS
      simp only [Finset.mem_coe, mem_workerFiles_iff] at hS
      exact Finset.insert_erase hS.2
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
      have huT : u ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      exact Finset.erase_insert huT
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin]

/-- Computation load `l = (K - 1).choose (r - 1)` of each worker `u : Fin K` when `1 ≤ r`. -/
theorem card_workerFiles {K r : ℕ} (hr : 1 ≤ r) (u : Fin K) :
    (workerFiles K r u).card = (K - 1).choose (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact card_workerFiles_succ K m u

/-- Sum of worker computation loads equals `r * f`. -/
theorem sum_card_workerFiles_eq {K r : ℕ} (hr : 1 ≤ r) :
    ∑ u : Fin K, (workerFiles K r u).card = r * (fileSubsets K r).card := by
  cases K with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp
  | succ K =>
    simp only [card_workerFiles hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, card_fileSubsets, Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simpa [Nat.add_sub_cancel, mul_comm] using Nat.add_one_mul_choose_eq K m

/-- Load-balance relation `K * l = r * f` between worker computation load `l` and total file
count `f` for `1 ≤ r`. -/
theorem mul_card_workerFiles_eq {K r : ℕ} (hr : 1 ≤ r) (u : Fin K) :
    K * (workerFiles K r u).card = r * (fileSubsets K r).card := by
  have hsum := sum_card_workerFiles_eq (K := K) hr
  have hconst : ∑ _v : Fin K, (workerFiles K r u).card =
      ∑ v : Fin K, (workerFiles K r v).card :=
    Finset.sum_congr rfl fun v _ ↦ by rw [card_workerFiles hr u, card_workerFiles hr v]
  rw [← hconst] at hsum
  simpa [Finset.sum_const, smul_eq_mul] using hsum

/-- Set of files jointly assigned to both worker `u` and worker `v`. -/
@[expose, nolint defsWithUnderscore]
def commonFiles (K r : ℕ) (u v : Fin K) : Finset (Finset (Fin K)) :=
  workerFiles K r u ∩ workerFiles K r v

/-- Definitional unfolding of `commonFiles`. -/
theorem commonFiles_def (K r : ℕ) (u v : Fin K) :
    commonFiles K r u v = workerFiles K r u ∩ workerFiles K r v :=
  rfl

@[grind =]
theorem mem_commonFiles_iff {K r : ℕ} {u v : Fin K} {S : Finset (Fin K)} :
    S ∈ commonFiles K r u v ↔ S.card = r ∧ u ∈ S ∧ v ∈ S := by
  simp only [commonFiles, Finset.mem_inter, mem_workerFiles_iff]
  tauto

/-- `commonFiles` is symmetric in the two workers. -/
theorem commonFiles_comm (K r : ℕ) (u v : Fin K) :
    commonFiles K r u v = commonFiles K r v u :=
  Finset.inter_comm _ _

/-- Number of common files shared by two distinct workers `u ≠ v` when redundancy is `m + 2`. -/
theorem card_commonFiles_add_two {K m : ℕ} {u v : Fin K} (huv : u ≠ v) :
    (commonFiles K (m + 2) u v).card = (K - 2).choose m := by
  have hbij : (commonFiles K (m + 2) u v).card =
      ((((Finset.univ : Finset (Fin K)).erase u).erase v).powersetCard m).card := by
    refine Finset.card_nbij' (fun S ↦ (S.erase u).erase v)
      (fun T ↦ insert u (insert v T)) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, mem_commonFiles_iff, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u (Finset.subset_univ S)), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1]
      omega
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard, mem_commonFiles_iff] at hT ⊢
      have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ T :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
      have huvT : u ∉ insert v T := by
        simp [huv, huT]
      refine ⟨?_, Finset.mem_insert_self u _, Finset.mem_insert_of_mem (Finset.mem_insert_self v T)⟩
      rw [Finset.card_insert_of_notMem huvT, Finset.card_insert_of_notMem hvT, hT.2]
    · intro S hS
      simp only [Finset.mem_coe, mem_commonFiles_iff] at hS
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      dsimp only
      rw [Finset.insert_erase hvS, Finset.insert_erase hS.2.1]
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ T :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
      have huvT : u ∉ insert v T := by
        simp [huv, huT]
      dsimp only
      rw [Finset.erase_insert huvT, Finset.erase_insert hvT]
  have hv_mem : v ∈ (Finset.univ : Finset (Fin K)).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv_mem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- Every pair of distinct workers processes `(K - 2).choose (r - 2)` files when `2 ≤ r`. -/
theorem card_commonFiles_of_ne {K r : ℕ} (hr : 2 ≤ r) {u v : Fin K} (huv : u ≠ v) :
    (commonFiles K r u v).card = (K - 2).choose (r - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact card_commonFiles_add_two huv

/-- Any two distinct workers share at least one file whenever `2 ≤ r ≤ K`. -/
theorem commonFiles_nonempty_of_ne {K r : ℕ} (hr : 2 ≤ r) (hrK : r ≤ K)
    {u v : Fin K} (huv : u ≠ v) : (commonFiles K r u v).Nonempty := by
  rw [← Finset.card_pos, card_commonFiles_of_ne hr huv]
  exact Nat.choose_pos (by omega)

/-! ### Distributed mini-batch SGD formulation (Section 2) -/

/-- Empirical risk `L(w) = (1 / n) * ∑ i, loss i w` over `n` training samples for parameter
vector `w : EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalLoss {n d : ℕ}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, loss i w) / (n : ℝ)

/-- True gradient sum `g_{t, S} = ∑ x ∈ batchFile S, ∇ loss x w` on the samples assigned to file
`S : Finset (Fin K)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def trueFileGradient {K n d : ℕ}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d))
    (batchFile : Finset (Fin K) → Finset (Fin n))
    (S : Finset (Fin K)) : EuclideanSpace ℝ (Fin d) :=
  ∑ x ∈ batchFile S, gradient (loss x) w

/-- Definitional unfolding of `trueFileGradient`. -/
theorem trueFileGradient_def {K n d : ℕ}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d))
    (batchFile : Finset (Fin K) → Finset (Fin n))
    (S : Finset (Fin K)) :
    trueFileGradient loss w batchFile S = ∑ x ∈ batchFile S, gradient (loss x) w :=
  rfl

/-- Vanilla mini-batch SGD parameter update `w - (η / |B|) • ∑ x ∈ B, ∇ loss x w`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vanillaSgdStep {n d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ) (batch : Finset (Fin n))
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  w - (η / (batch.card : ℝ)) • ∑ x ∈ batch, gradient (loss x) w

/-- Definitional unfolding of `vanillaSgdStep`. -/
theorem vanillaSgdStep_def {n d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ) (batch : Finset (Fin n))
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    vanillaSgdStep w η batch loss =
      w - (η / (batch.card : ℝ)) • ∑ x ∈ batch, gradient (loss x) w :=
  rfl

/-- When a mini-batch `batch` is partitioned into disjoint files `batchFile S` over
`S ∈ fileSubsets K r`, the sum of per-file true gradients equals the full mini-batch gradient sum.
-/
theorem sum_trueFileGradient_eq {K r n d : ℕ}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d))
    (batch : Finset (Fin n))
    (batchFile : Finset (Fin K) → Finset (Fin n))
    (hdisj : (fileSubsets K r : Set (Finset (Fin K))).PairwiseDisjoint batchFile)
    (hpart : batch = (fileSubsets K r).biUnion batchFile) :
    ∑ S ∈ fileSubsets K r, trueFileGradient loss w batchFile S =
      ∑ x ∈ batch, gradient (loss x) w := by
  rw [hpart, Finset.sum_biUnion hdisj]
  rfl

/-- Vanilla mini-batch SGD update expressed in terms of per-file true gradients. -/
theorem vanillaSgdStep_eq_fileGradients {K r n d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (batch : Finset (Fin n))
    (batchFile : Finset (Fin K) → Finset (Fin n))
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hdisj : (fileSubsets K r : Set (Finset (Fin K))).PairwiseDisjoint batchFile)
    (hpart : batch = (fileSubsets K r).biUnion batchFile) :
    vanillaSgdStep w η batch loss =
      w - (η / (batch.card : ℝ)) •
        ∑ S ∈ fileSubsets K r, trueFileGradient loss w batchFile S := by
  rw [vanillaSgdStep_def, sum_trueFileGradient_eq loss w batch batchFile hdisj hpart]

/-! ### Concrete Example 1 (`K = 7, r = 3`) -/

/-- Concrete task-assignment parameters for `K = 7` workers and redundancy `r = 3`: `35` files,
worker computation load `15`, and `5` shared files for every pair of distinct workers. -/
theorem example_K7_r3 :
    (fileSubsets 7 3).card = 35 ∧
      (∀ u : Fin 7, (workerFiles 7 3 u).card = 15) ∧
      (∀ u v : Fin 7, u ≠ v → (commonFiles 7 3 u v).card = 5) := by
  refine ⟨by decide, fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [card_workerFiles (by omega)]
    decide
  · rw [card_commonFiles_of_ne (by omega) huv]
    decide

example :
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
    let loss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ (i : ℝ) + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 2)) x
    empiricalLoss loss w = 13 / 2 ∧
      vanillaSgdStep w 1 Finset.univ loss = EuclideanSpace.single 0 1 := by
  intro w loss
  have hgrad : ∀ i : Fin 2, gradient (loss i) w = EuclideanSpace.single 0 2 := by
    intro i
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (i : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w :=
      hasFDerivAt_const (i : ℝ) w
    have hlin : HasFDerivAt
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 2))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 2)) w :=
      ContinuousLinearMap.hasFDerivAt _
    have hsum : HasFDerivAt (loss i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 2)) w := by
      simpa only [loss, Pi.add_def, zero_add] using hconst.add hlin
    exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient
  refine ⟨?_, ?_⟩
  · have hinner : inner ℝ (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) w = (6 : ℝ) := by
      simp [w, EuclideanSpace.inner_single_left]
      norm_num
    simp [empiricalLoss, loss, Fin.sum_univ_two, InnerProductSpace.toDual_apply_apply, hinner]
    norm_num
  · simp only [vanillaSgdStep, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
      Fin.sum_univ_two, hgrad]
    ext k
    fin_cases k <;> simp [w]
    norm_num

end Papers.arxiv_2108_02416
