module

/-
Source paper attribution (adapted work):
- Author: Kan Jiang
- Title: "On some fractal sets only containing irrationals"
- Source: arXiv:2103.12914 (v6), https://arxiv.org/abs/2103.12914
- Copyright: Copyright © 2021 Kan Jiang. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted and modified
  from the mathematical content of arXiv:2103.12914v6.
- Non-endorsement: No endorsement by the original author is implied.
-/

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
public import Papers.arxiv_2103_12914.IntegerExpanding

import Mathlib.Data.Fin.VecNotation

/-!
# Overlapping Homogeneous Self-Similar Sets Only Containing Irrationals

This module formalizes the self-similar iterated function system application of Kan Jiang,
*On some fractal sets only containing irrationals* (`arXiv:2103.12914v6`), showing that if $K$ is
a nowhere-dense attractor in $[0, 1]$ of a homogeneous rational-translation IFS
$\{f_i(x) = (x + a_i) / q\}_{i = 1}^n$ ($q \ge 3$, $a_i \in \mathbb{Q} \cap [0, q - 1]$), then
$K - t$, $K + t$, and $(K \setminus \{0\}) / t$ consist solely of irrational numbers whenever
$t \in (0, 1)$ has universal base-$q$ digits, and $t (K \setminus \{0\})$ consists solely of
irrational numbers whenever $t > 1$ and $1 / t$ has universal base-$q$ digits. We also construct a
concrete non-degenerate overlapping three-branch base-$5$ system failing the Open Set Condition
with positive Hausdorff dimension $\ge \log 2 / \log 5$ and instantiate all hypotheses of the
theorem simultaneously.

## Main declarations

- `Papers.arxiv_2103_12914.homogeneousAffineIFS`,
  `Papers.arxiv_2103_12914.homogeneousAffineIFS_def`,
  `Papers.arxiv_2103_12914.homogeneousAffineIFS_apply`,
  `Papers.arxiv_2103_12914.isContractingSimilarity_homogeneousAffineIFS`,
  `Papers.arxiv_2103_12914.isHyperbolicIFS_homogeneousAffineIFS`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_def`,
  `Papers.arxiv_2103_12914.isCompact_homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.nonempty_homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.iUnion_image_homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.image_homogeneousAffineAttractor_subset`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_subset_Icc`,
  `Papers.arxiv_2103_12914.range_simCodingMap_homogeneousAffineIFS`,
  `Papers.arxiv_2103_12914.simCodingMap_homogeneousAffineIFS_mem`,
  `Papers.arxiv_2103_12914.mul_pow_simCodingMap_homogeneousAffineIFS_eq`,
  `Papers.arxiv_2103_12914.exists_seq_mul_pow_eq_of_mem_homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_add_mul_sub_one_eq_image_add`,
  `Papers.arxiv_2103_12914.volume_homogeneousAffineAttractor_eq_zero_of_card_lt`,
  `Papers.arxiv_2103_12914.isNowhereDense_homogeneousAffineAttractor_of_card_lt`: homogeneous
  contracting
  affine similarity IFS $f_i(x) = (x + a_i) / q$, its compact attractor, symbolic $q^k$-scaling
  decomposition, translation conjugacy, and Lebesgue nullness / nowhere-density when $|\iota| < q$.
- `Papers.arxiv_2103_12914.homogeneousAffineAttractor_sub_add_div_subset_irrational_of_two_le`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_mul_subset_irrational_of_two_le`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_mul_subset_irrational`: irrationality of $K
  - t$, $K + t$,
  $(K \setminus \{0\}) / t$, and $t (K \setminus \{0\})$ for nowhere-dense rational-translation
  homogeneous attractors under base-$q$ digit universality.
- `Papers.arxiv_2103_12914.overlappingFiveShifts`,
  `Papers.arxiv_2103_12914.overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.overlappingFiveIFS_exact_overlap`,
  `Papers.arxiv_2103_12914.nonempty_inter_branches_overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.not_satisfiesOSC_overlappingFiveIFS`,
  `Papers.arxiv_2103_12914.volume_overlappingFiveAttractor_eq_zero`,
  `Papers.arxiv_2103_12914.isNowhereDense_preimage_Icc_overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.le_dimH_overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.uncountable_overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.exists_overlapping_selfSimilar_irrational_shifts`,
  `Papers.arxiv_2103_12914.exists_overlapping_selfSimilar_attractor_subset_irrational`: explicit
  three-branch
  overlapping self-similar witness in base $5$ with rational shifts $(0, 4 / 5, 4)$ failing OSC,
  having Hausdorff dimension at least $\log 2 / \log 5$, and yielding uncountable overlapping
  self-similar sets consisting solely of irrational numbers.

## Source correspondence

- Abstract (`main.tex` lines 72–73) and Section 1 (`main.tex` line 156):
  `Papers.arxiv_2103_12914.overlappingFiveShifts`,
  `Papers.arxiv_2103_12914.overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.not_satisfiesOSC_overlappingFiveIFS`,
  `Papers.arxiv_2103_12914.le_dimH_overlappingFiveAttractor`,
  `Papers.arxiv_2103_12914.exists_overlapping_selfSimilar_irrational_shifts`,
  `Papers.arxiv_2103_12914.exists_overlapping_selfSimilar_attractor_subset_irrational`.
- Theorem 1.8 (``, `main.tex` lines 157–168) and Proof of Theorem 1.8 (`main.tex`
  lines 281–311):
  `Papers.arxiv_2103_12914.homogeneousAffineIFS`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.mul_pow_simCodingMap_homogeneousAffineIFS_eq`,
  `Papers.arxiv_2103_12914.exists_seq_mul_pow_eq_of_mem_homogeneousAffineAttractor`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_sub_add_div_subset_irrational_of_two_le`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_mul_subset_irrational_of_two_le`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.homogeneousAffineAttractor_mul_subset_irrational`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_12914

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Homogeneous rational-shift affine iterated function systems -/

section HomogeneousAffineIFS

/-- The homogeneous one-dimensional affine iterated function system $f_i(x) = (x + a_i) / q$ on
$\mathbb{R}$ with common integer denominator $q \in \mathbb{N}$ and translation family
$a : \iota \to \mathbb{R}$. -/
noncomputable def homogeneousAffineIFS (q : ℕ) {ι : Type*} (a : ι → ℝ) (i : ι) (x : ℝ) : ℝ :=
  (x + a i) / (q : ℝ)

/-- Definitional expansion of `Papers.arxiv_2103_12914.homogeneousAffineIFS`. -/
theorem homogeneousAffineIFS_def (q : ℕ) {ι : Type*} (a : ι → ℝ) :
    homogeneousAffineIFS q a = fun i x ↦ (x + a i) / (q : ℝ) := rfl

@[simp, grind =]
theorem homogeneousAffineIFS_apply (q : ℕ) {ι : Type*} (a : ι → ℝ) (i : ι) (x : ℝ) :
    homogeneousAffineIFS q a i x = (x + a i) / (q : ℝ) := rfl

/-- For $q \ge 2$, each branch of `Papers.arxiv_2103_12914.homogeneousAffineIFS q a` is a
contracting similarity on $\mathbb{R}$ with similarity ratio $1 / q$. -/
theorem isContractingSimilarity_homogeneousAffineIFS {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    (a : ι → ℝ) (i : ι) :
    IsContractingSimilarity (1 / (q : ℝ)) (homogeneousAffineIFS q a i) := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt_one
  refine ⟨one_div_pos.mpr hq_pos, (div_lt_one hq_pos).mpr hq_gt_one, fun x y ↦ ?_⟩
  rw [homogeneousAffineIFS_apply, homogeneousAffineIFS_apply, Real.dist_eq, Real.dist_eq,
    show (x + a i) / (q : ℝ) - (y + a i) / (q : ℝ) = (1 / (q : ℝ)) * (x - y) by ring,
    abs_mul, abs_of_pos (one_div_pos.mpr hq_pos)]

/-- For $q \ge 2$ and a finite index type $\iota$, `Papers.arxiv_2103_12914.homogeneousAffineIFS q
a` is a hyperbolic iterated function system on $\mathbb{R}$. -/
theorem isHyperbolicIFS_homogeneousAffineIFS {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Finite ι]
    (a : ι → ℝ) :
    IsHyperbolicIFS (homogeneousAffineIFS q a) :=
  isHyperbolicIFS_of_isContractingSimilarity (isContractingSimilarity_homogeneousAffineIFS hq a)

/-- The unique nonempty compact attractor $K \subseteq \mathbb{R}$ of
`Papers.arxiv_2103_12914.homogeneousAffineIFS q a` for $q \ge 2$ and a finite nonempty
alphabet $\iota$. -/
noncomputable def homogeneousAffineAttractor {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) : Set ℝ :=
  ((isHyperbolicIFS_homogeneousAffineIFS hq a).attractor : Set ℝ)

/-- Definitional expansion of `Papers.arxiv_2103_12914.homogeneousAffineAttractor`. -/
theorem homogeneousAffineAttractor_def {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) :
    homogeneousAffineAttractor hq a =
      ((isHyperbolicIFS_homogeneousAffineIFS hq a).attractor : Set ℝ) := rfl

/-- The attractor `Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` is compact. -/
theorem isCompact_homogeneousAffineAttractor {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) :
    IsCompact (homogeneousAffineAttractor hq a) :=
  (isHyperbolicIFS_homogeneousAffineIFS hq a).attractor.isCompact

/-- The attractor `Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` is nonempty. -/
theorem nonempty_homogeneousAffineAttractor {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) :
    (homogeneousAffineAttractor hq a).Nonempty :=
  (isHyperbolicIFS_homogeneousAffineIFS hq a).attractor.nonempty

/-- Self-similarity identity $\bigcup_{i \in \iota} f_i(K) = K$ for
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a`. -/
@[simp]
theorem iUnion_image_homogeneousAffineAttractor {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) :
    (⋃ i : ι, homogeneousAffineIFS q a i '' homogeneousAffineAttractor hq a) =
      homogeneousAffineAttractor hq a :=
  iUnion_image_attractor (isHyperbolicIFS_homogeneousAffineIFS hq a)

/-- Each branch $f_i$ maps `Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` into itself.
-/
theorem image_homogeneousAffineAttractor_subset {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) (i : ι) :
    homogeneousAffineIFS q a i '' homogeneousAffineAttractor hq a ⊆
      homogeneousAffineAttractor hq a :=
  image_attractor_subset (isHyperbolicIFS_homogeneousAffineIFS hq a) i

/-- If every translation parameter $a_i$ belongs to $[0, q - 1]$ ($q \ge 2$), then
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` is contained in $[0, 1]$. -/
theorem homogeneousAffineAttractor_subset_Icc {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] {a : ι → ℝ} (ha : ∀ i : ι, a i ∈ Set.Icc (0 : ℝ) ((q : ℝ) - 1)) :
    homogeneousAffineAttractor hq a ⊆ Set.Icc (0 : ℝ) 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  refine attractor_subset_of_mapsTo (isHyperbolicIFS_homogeneousAffineIFS hq a) isClosed_Icc
    (nonempty_Icc.mpr zero_le_one) fun i x hx ↦ ?_
  rw [homogeneousAffineIFS_apply, mem_Icc]
  exact ⟨div_nonneg (add_nonneg hx.1 (ha i).1) hq_pos.le,
    (div_le_one hq_pos).mpr (by linarith [hx.2, (ha i).2])⟩

/-- The range of `Dynamics.simCodingMap` for `Papers.arxiv_2103_12914.homogeneousAffineIFS q a`
equals `Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a`. -/
theorem range_simCodingMap_homogeneousAffineIFS {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) :
    Set.range (simCodingMap (homogeneousAffineIFS q a)) = homogeneousAffineAttractor hq a := by
  rw [range_simCodingMap_eq_attractor (isContractingSimilarity_homogeneousAffineIFS hq a),
    IsHyperbolicIFSWith.attractor_eq, homogeneousAffineAttractor_def]

/-- Every coded point of `Papers.arxiv_2103_12914.homogeneousAffineIFS q a` belongs to
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a`. -/
theorem simCodingMap_homogeneousAffineIFS_mem {q : ℕ} (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    [Nonempty ι] (a : ι → ℝ) (ω : ℕ → ι) :
    simCodingMap (homogeneousAffineIFS q a) ω ∈ homogeneousAffineAttractor hq a := by
  rw [← range_simCodingMap_homogeneousAffineIFS hq a]
  exact mem_range_self ω

private lemma mul_simCodingMap_homogeneousAffineIFS_eq {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    [Finite ι] [Nonempty ι] (a : ι → ℝ) (ω : ℕ → ι) :
    (q : ℝ) * simCodingMap (homogeneousAffineIFS q a) ω =
      a (ω 0) + simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (1 + m)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprep := simCodingMap_seqPrepend (isContractingSimilarity_homogeneousAffineIFS hq a)
    (ω 0) (seqShift ω)
  rw [seqPrepend_zero_seqShift, homogeneousAffineIFS_apply] at hprep
  have hshift : seqShift ω = fun m ↦ ω (1 + m) := by
    ext m; simp [seqShift_apply, Nat.add_comm]
  rw [hshift] at hprep
  rw [hprep, mul_div_cancel₀ _ hq_ne, add_comm]

/-- For $q \ge 2$ and every symbolic sequence $\omega : \mathbb{N} \to \iota$, multiplying the
coded point $\pi(\omega)$ by $q^k$ splits off the big-endian prefix sum
$\sum_{j < k} q^{k - 1 - j} a_{\omega(j)}$ plus the shifted coded point
$\pi(m \mapsto \omega(k + m))$. -/
theorem mul_pow_simCodingMap_homogeneousAffineIFS_eq {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    [Finite ι] [Nonempty ι] (a : ι → ℝ) (ω : ℕ → ι) (k : ℕ) :
    (q : ℝ) ^ k * simCodingMap (homogeneousAffineIFS q a) ω =
      (∑ j ∈ Finset.range k, (q : ℝ) ^ (k - 1 - j) * a (ω j)) +
        simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (k + m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := mul_simCodingMap_homogeneousAffineIFS_eq hq a (fun m ↦ ω (k + m))
    simp only [Nat.add_zero] at hstep
    have hshift : (fun m ↦ ω (k + (1 + m))) = fun m ↦ ω (k + 1 + m) := by
      ext m; congr 1; omega
    rw [hshift] at hstep
    have hsum : (q : ℝ) * ∑ j ∈ Finset.range k, (q : ℝ) ^ (k - 1 - j) * a (ω j) =
        ∑ j ∈ Finset.range k, (q : ℝ) ^ (k - j) * a (ω j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    calc
      (q : ℝ) ^ (k + 1) * simCodingMap (homogeneousAffineIFS q a) ω
          = (q : ℝ) * ((q : ℝ) ^ k * simCodingMap (homogeneousAffineIFS q a) ω) := by
            rw [pow_succ', mul_assoc]
      _ = (q : ℝ) * (∑ j ∈ Finset.range k, (q : ℝ) ^ (k - 1 - j) * a (ω j)) +
            (q : ℝ) * simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (k + m)) := by
            rw [ih, mul_add]
      _ = (∑ j ∈ Finset.range (k + 1), (q : ℝ) ^ (k + 1 - 1 - j) * a (ω j)) +
            simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (k + 1 + m)) := by
            rw [hsum, hstep, Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_assoc]

/-- Every point $x$ in `Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` admits a symbolic
coding sequence $\omega : \mathbb{N} \to \iota$ such that for all $k \in \mathbb{N}$, $q^k x$
equals $\sum_{j < k} q^{k - 1 - j} a_{\omega(j)}$ plus a shifted coded point in
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a`. -/
theorem exists_seq_mul_pow_eq_of_mem_homogeneousAffineAttractor {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → ℝ) {x : ℝ}
    (hx : x ∈ homogeneousAffineAttractor hq a) :
    ∃ ω : ℕ → ι, ∀ k : ℕ,
      (q : ℝ) ^ k * x =
        (∑ j ∈ Finset.range k, (q : ℝ) ^ (k - 1 - j) * a (ω j)) +
          simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (k + m)) ∧
      simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (k + m)) ∈
        homogeneousAffineAttractor hq a := by
  rw [← range_simCodingMap_homogeneousAffineIFS hq a] at hx
  obtain ⟨ω, rfl⟩ := hx
  exact ⟨ω, fun k ↦ ⟨mul_pow_simCodingMap_homogeneousAffineIFS_eq hq a ω k,
    simCodingMap_homogeneousAffineIFS_mem hq a _⟩⟩

/-- Adding $(q - 1) t$ to every translation parameter shifts
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` by $t$. -/
theorem homogeneousAffineAttractor_add_mul_sub_one_eq_image_add {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → ℝ) (t : ℝ) :
    homogeneousAffineAttractor hq (fun i ↦ a i + ((q : ℝ) - 1) * t) =
      (· + t) '' homogeneousAffineAttractor hq a := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight t
  have hconj : ∀ (i : ι) (u : ℝ),
      homogeneousAffineIFS q (fun j ↦ a j + ((q : ℝ) - 1) * t) i u =
        e (homogeneousAffineIFS q a i (e.symm u)) := fun i u ↦ by
    change (u + (a i + ((q : ℝ) - 1) * t)) / (q : ℝ) = ((u - t) + a i) / (q : ℝ) + t
    field_simp [hq_ne]
    ring
  have hmap := map_homeomorph_attractor_eq e
    (iUnion_image_attractor (isHyperbolicIFS_homogeneousAffineIFS hq a)) hconj
    (isHyperbolicIFS_homogeneousAffineIFS hq (fun j ↦ a j + ((q : ℝ) - 1) * t))
  exact (congrArg SetLike.coe hmap).symm

/-- Whenever $|\iota| < q$ ($q \ge 2$), the attractor
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` has Lebesgue measure zero. -/
theorem volume_homogeneousAffineAttractor_eq_zero_of_card_lt {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → ℝ) (hcard : Fintype.card ι < q) :
    MeasureTheory.volume (homogeneousAffineAttractor hq a) = 0 := by
  set K : Set ℝ := homogeneousAffineAttractor hq a
  have hsim := isContractingSimilarity_homogeneousAffineIFS hq a
  have hK_lt_top : volume K < ⊤ := (isCompact_homogeneousAffineAttractor hq a).measure_lt_top
  have hK_ne_top : volume K ≠ ⊤ := hK_lt_top.ne
  have hbranch : ∀ i : ι, volume (homogeneousAffineIFS q a i '' K) =
      ENNReal.ofReal (1 / (q : ℝ)) * volume K := fun i ↦ by
    have hw := IsContractingSimilarity.volume_wordMap_image hsim [i] K
    simpa only [wordMap_singleton, wordProd_cons, wordProd_nil, mul_one] using hw
  have hle : volume K ≤ (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (1 / (q : ℝ)) * volume K) := by
    calc
      volume K = volume (⋃ i : ι, homogeneousAffineIFS q a i '' K) := by
        rw [iUnion_image_homogeneousAffineAttractor]
      _ ≤ ∑ i : ι, volume (homogeneousAffineIFS q a i '' K) := measure_iUnion_fintype_le _ _
      _ = (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (1 / (q : ℝ)) * volume K) := by
        simp_rw [hbranch, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hrhs_ne_top :
      (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (1 / (q : ℝ)) * volume K) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_ne_top)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hratio_lt : (Fintype.card ι : ℝ) * (1 / (q : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hq_pos]
    exact_mod_cast hcard
  have hv_nonneg : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hv_zero : (volume K).toReal = 0 := by nlinarith
  exact ((ENNReal.toReal_eq_zero_iff (volume K)).mp hv_zero).resolve_right hK_ne_top

/-- Whenever $|\iota| < q$ ($q \ge 2$), the attractor
`Papers.arxiv_2103_12914.homogeneousAffineAttractor hq a` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_homogeneousAffineAttractor_of_card_lt {q : ℕ} (hq : 2 ≤ q) {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → ℝ) (hcard : Fintype.card ι < q) :
    IsNowhereDense (homogeneousAffineAttractor hq a) := by
  set K : Set ℝ := homogeneousAffineAttractor hq a
  rw [(isCompact_homogeneousAffineAttractor hq a).isClosed.isNowhereDense_iff,
    eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hIoo_sub : Set.Ioo (x - ε) (x + ε) ⊆ K := fun y hy ↦ by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hvol_le : volume (Set.Ioo (x - ε) (x + ε)) ≤ volume K := measure_mono hIoo_sub
  rw [Real.volume_Ioo, volume_homogeneousAffineAttractor_eq_zero_of_card_lt hq a hcard,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol_le
  linarith

end HomogeneousAffineIFS

/-! ### Irrationality of shifted and scaled rational-translation self-similar sets -/

section IrrationalHomogeneousAttractor

private lemma exists_rat_decomp_of_mem_homogeneousAffineAttractor {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha_rat : ∀ i : ι, a i ∈ Set.range ((↑) : ℚ → ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ homogeneousAffineAttractor hq a, ∀ k ≥ 1,
      ∃ z : ℤ, ∃ b ∈ homogeneousAffineAttractor hq a,
        (q : ℝ) ^ k * x = (z : ℝ) / (D : ℝ) + b := by
  classical
  let qVec : ι → ℚ := fun i ↦ (ha_rat i).choose
  have hqVec : ∀ i : ι, ((qVec i : ℚ) : ℝ) = a i := fun i ↦ (ha_rat i).choose_spec
  let D : ℕ := ∏ i : ι, (qVec i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (qVec i).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let numVec : ι → ℤ := fun i ↦
    (qVec i).num * ((∏ j ∈ Finset.univ.erase i, (qVec j).den : ℕ) : ℤ)
  have ha_div : ∀ i : ι, a i = (numVec i : ℝ) / (D : ℝ) := fun i ↦ by
    have hsplit : (qVec i).den * ∏ j ∈ Finset.univ.erase i, (qVec j).den = D :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ (qVec j).den) (Finset.mem_univ i)
    have hden_ne : ((qVec i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qVec i).pos.ne'
    rw [← hqVec i, Rat.cast_def, div_eq_div_iff hden_ne hD_ne, ← hsplit]
    dsimp only [numVec]
    push_cast
    ring
  refine ⟨D, hD_pos, fun x hx k _ ↦ ?_⟩
  obtain ⟨ω, hω⟩ := exists_seq_mul_pow_eq_of_mem_homogeneousAffineAttractor hq a hx
  obtain ⟨hxk, hb_mem⟩ := hω k
  let z : ℤ := ∑ j ∈ Finset.range k, (q : ℤ) ^ (k - 1 - j) * numVec (ω j)
  refine ⟨z, simCodingMap (homogeneousAffineIFS q a) (fun m ↦ ω (k + m)), hb_mem, ?_⟩
  rw [hxk]
  congr 1
  simp_rw [ha_div, ← mul_div_assoc, ← Finset.sum_div]
  dsimp only [z]
  push_cast
  rfl

private lemma not_eq_rat_add_mul_of_rat_decomp {q D : ℕ} (hD : 0 < D) {B : Set ℝ}
    (hB_bdd : Bornology.IsBounded B) (hB_nd : IsNowhereDense B) {x : ℝ}
    (hx : ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ B, (q : ℝ) ^ k * x = (z : ℝ) / (D : ℝ) + b) {u : ℝ}
    (hu : ∀ S : Set ℝ, IsNowhereDense S →
      ¬ Set.range (fun k : ℕ ↦ Int.fract ((q : ℝ) ^ k * u)) ⊆ S)
    (r c : ℚ) (hc : c ≠ 0) :
    u ≠ (r : ℝ) + (c : ℝ) * x := by
  intro heq
  obtain ⟨S, hS_nd, hS_sub⟩ :=
    exists_isNowhereDense_superset_range_fract_pow_mul_rat_add_mul hD hB_bdd hB_nd hx r c hc
  rw [← heq] at hS_sub
  exact hu S hS_nd hS_sub

private lemma sub_add_div_subset_irrational_of_rat_decomp {q D : ℕ} (hD : 0 < D) {B : Set ℝ}
    (hB_bdd : Bornology.IsBounded B) (hB_nd : IsNowhereDense B)
    (hB_decomp : ∀ x ∈ B, ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ B,
      (q : ℝ) ^ k * x = (z : ℝ) / (D : ℝ) + b)
    {u : ℝ} (hu0 : u ≠ 0)
    (hu : ∀ S : Set ℝ, IsNowhereDense S →
      ¬ Set.range (fun k : ℕ ↦ Int.fract ((q : ℝ) ^ k * u)) ⊆ S) :
    ((· - u) '' B) ⊆ {y : ℝ | Irrational y} ∧
      ((· + u) '' B) ⊆ {y : ℝ | Irrational y} ∧
      ((· / u) '' (B \ {0})) ⊆ {y : ℝ | Irrational y} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hxB, rfl⟩ ⟨r, hr⟩
    refine not_eq_rat_add_mul_of_rat_decomp hD hB_bdd hB_nd (hB_decomp x hxB) hu
      (-r) 1 one_ne_zero ?_
    dsimp only at hr
    push_cast; linarith
  · rintro _ ⟨x, hxB, rfl⟩ ⟨r, hr⟩
    refine not_eq_rat_add_mul_of_rat_decomp hD hB_bdd hB_nd (hB_decomp x hxB) hu
      r (-1) (by norm_num) ?_
    dsimp only at hr
    push_cast; linarith
  · rintro _ ⟨x, ⟨hxB, hx0⟩, rfl⟩ ⟨r, hr⟩
    dsimp only at hr
    have hx_eq : x = (r : ℝ) * u := (div_eq_iff hu0).mp hr.symm
    have hr0 : r ≠ 0 := fun h0 ↦ hx0 (by simp [hx_eq, h0])
    have hrR0 : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
    refine not_eq_rat_add_mul_of_rat_decomp hD hB_bdd hB_nd (hB_decomp x hxB) hu
      0 r⁻¹ (inv_ne_zero hr0) ?_
    push_cast; rw [zero_add, hx_eq, inv_mul_cancel_left₀ hrR0]

/-- Let $q \ge 2$ and let $\iota$ be a finite nonempty index type with rational translations
$a_i \in \mathbb{Q} \cap [0, q - 1]$ whose attractor $K = \mathrm{homogeneousAffineAttractor}\, a$
is nowhere dense in $[0, 1]$. For every $t \in (0, 1)$ having universal base-$q$ digits, each of
$K - t$, $K + t$, and $(K \setminus \{0\}) / t$ consists solely of irrational numbers. -/
theorem homogeneousAffineAttractor_sub_add_div_subset_irrational_of_two_le {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha_rat : ∀ i : ι, a i ∈ Set.range ((↑) : ℚ → ℝ))
    (ha_mem : ∀ i : ι, a i ∈ Set.Icc (0 : ℝ) ((q : ℝ) - 1))
    (hK_nd : IsNowhereDense
      ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' homogeneousAffineAttractor hq a))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_univ : Real.HasUniversalDigits q t) :
    ((· - t) '' homogeneousAffineAttractor hq a) ⊆ {y : ℝ | Irrational y} ∧
      ((· + t) '' homogeneousAffineAttractor hq a) ⊆ {y : ℝ | Irrational y} ∧
      ((· / t) '' (homogeneousAffineAttractor hq a \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have hK_Icc := homogeneousAffineAttractor_subset_Icc hq ha_mem
  obtain ⟨D, hD_pos, hdecomp⟩ := exists_rat_decomp_of_mem_homogeneousAffineAttractor hq ha_rat
  exact sub_add_div_subset_irrational_of_rat_decomp hD_pos
    ((Metric.isBounded_Icc (0 : ℝ) 1).subset hK_Icc)
    ((isNowhereDense_preimage_Icc_iff hK_Icc).mp hK_nd) hdecomp ht.1.ne'
    (fun _ hS ↦ ht_univ.not_subset_of_isNowhereDense (Nat.lt_of_lt_of_le Nat.one_lt_two hq) hS)

/-- Let $q \ge 2$ and let $\iota$ be a finite nonempty index type with rational translations
$a_i \in \mathbb{Q} \cap [0, q - 1]$ whose attractor $K = \mathrm{homogeneousAffineAttractor}\, a$
is nowhere dense in $[0, 1]$. For every $t > 1$ such that $1 / t$ has universal base-$q$ digits,
$t (K \setminus \{0\})$ consists solely of irrational numbers. -/
theorem homogeneousAffineAttractor_mul_subset_irrational_of_two_le {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha_rat : ∀ i : ι, a i ∈ Set.range ((↑) : ℚ → ℝ))
    (ha_mem : ∀ i : ι, a i ∈ Set.Icc (0 : ℝ) ((q : ℝ) - 1))
    (hK_nd : IsNowhereDense
      ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' homogeneousAffineAttractor hq a))
    {t : ℝ} (ht : 1 < t) (ht_univ : Real.HasUniversalDigits q (1 / t)) :
    ((t * ·) '' (homogeneousAffineAttractor hq a \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv_Ioo : 1 / t ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr ht0, (div_lt_one ht0).mpr ht⟩
  have hdiv := (homogeneousAffineAttractor_sub_add_div_subset_irrational_of_two_le hq ha_rat
    ha_mem hK_nd hinv_Ioo ht_univ).2.2
  rintro _ ⟨x, hx, rfl⟩
  refine hdiv ⟨x, hx, ?_⟩
  dsimp only
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- Let $n \ge 1$, $q \ge 3$, and $a : \mathrm{Fin}\, n \to \mathbb{R}$ satisfy
$a_i \in \mathbb{Q} \cap [0, q - 1]$, and suppose the attractor $K$ of
$\{f_i(x) = (x + a_i) / q\}_{i = 1}^n$ is nowhere dense in $[0, 1]$. For every $t \in (0, 1)$
having universal base-$q$ digits, each of $K - t$, $K + t$, and $(K \setminus \{0\}) / t$ consists
solely of irrational numbers. -/
theorem homogeneousAffineAttractor_sub_add_div_subset_irrational {n : ℕ} [NeZero n] {q : ℕ}
    (hq : 3 ≤ q) {a : Fin n → ℝ}
    (ha_rat : ∀ i : Fin n, a i ∈ Set.range ((↑) : ℚ → ℝ))
    (ha_mem : ∀ i : Fin n, a i ∈ Set.Icc (0 : ℝ) ((q : ℝ) - 1))
    (hK_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      homogeneousAffineAttractor (Nat.le_trans (by decide : 2 ≤ 3) hq) a))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_univ : Real.HasUniversalDigits q t) :
    ((· - t) '' homogeneousAffineAttractor (Nat.le_trans (by decide : 2 ≤ 3) hq) a) ⊆
        {y : ℝ | Irrational y} ∧
      ((· + t) '' homogeneousAffineAttractor (Nat.le_trans (by decide : 2 ≤ 3) hq) a) ⊆
        {y : ℝ | Irrational y} ∧
      ((· / t) '' (homogeneousAffineAttractor (Nat.le_trans (by decide : 2 ≤ 3) hq) a \ {0})) ⊆
        {y : ℝ | Irrational y} :=
  homogeneousAffineAttractor_sub_add_div_subset_irrational_of_two_le
    (Nat.le_trans (by decide : 2 ≤ 3) hq) ha_rat ha_mem hK_nd ht ht_univ

/-- Let $n \ge 1$, $q \ge 3$, and $a : \mathrm{Fin}\, n \to \mathbb{R}$ satisfy
$a_i \in \mathbb{Q} \cap [0, q - 1]$, and suppose the attractor $K$ of
$\{f_i(x) = (x + a_i) / q\}_{i = 1}^n$ is nowhere dense in $[0, 1]$. For every $t > 1$ such that
$1 / t$ has universal base-$q$ digits, $t (K \setminus \{0\})$ consists solely of irrational
numbers. -/
theorem homogeneousAffineAttractor_mul_subset_irrational {n : ℕ} [NeZero n] {q : ℕ}
    (hq : 3 ≤ q) {a : Fin n → ℝ}
    (ha_rat : ∀ i : Fin n, a i ∈ Set.range ((↑) : ℚ → ℝ))
    (ha_mem : ∀ i : Fin n, a i ∈ Set.Icc (0 : ℝ) ((q : ℝ) - 1))
    (hK_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      homogeneousAffineAttractor (Nat.le_trans (by decide : 2 ≤ 3) hq) a))
    {t : ℝ} (ht : 1 < t) (ht_univ : Real.HasUniversalDigits q (1 / t)) :
    ((t * ·) '' (homogeneousAffineAttractor (Nat.le_trans (by decide : 2 ≤ 3) hq) a \ {0})) ⊆
      {y : ℝ | Irrational y} :=
  homogeneousAffineAttractor_mul_subset_irrational_of_two_le
    (Nat.le_trans (by decide : 2 ≤ 3) hq) ha_rat ha_mem hK_nd ht ht_univ

end IrrationalHomogeneousAttractor

/-! ### Explicit non-degenerate overlapping self-similar witness in base $5$ -/

section OverlappingFiveWitness

/-- Three-branch rational translation vector $(0, 4 / 5, 4)$ in $\mathbb{Q} \cap [0, 4]$ generating
an exact-overlap homogeneous self-similar IFS in base $q = 5$. -/
noncomputable def overlappingFiveShifts : Fin 3 → ℝ :=
  ![0, 4 / 5, 4]

/-- Definitional expansion of `Papers.arxiv_2103_12914.overlappingFiveShifts`. -/
theorem overlappingFiveShifts_def :
    overlappingFiveShifts = ![0, 4 / 5, 4] := rfl

@[simp, grind =]
theorem overlappingFiveShifts_zero : overlappingFiveShifts 0 = 0 := rfl

@[simp, grind =]
theorem overlappingFiveShifts_one : overlappingFiveShifts 1 = 4 / 5 := rfl

@[simp, grind =]
theorem overlappingFiveShifts_two : overlappingFiveShifts 2 = 4 := rfl

/-- Compact attractor $K \subseteq [0, 1]$ of the three-branch overlapping base-$5$ IFS
$f_0(x) = x / 5$, $f_1(x) = (x + 4 / 5) / 5$, $f_2(x) = (x + 4) / 5$. -/
noncomputable def overlappingFiveAttractor : Set ℝ :=
  homogeneousAffineAttractor (by decide : 2 ≤ 5) overlappingFiveShifts

/-- Definitional expansion of `Papers.arxiv_2103_12914.overlappingFiveAttractor`. -/
theorem overlappingFiveAttractor_def :
    overlappingFiveAttractor =
      homogeneousAffineAttractor (by decide : 2 ≤ 5) overlappingFiveShifts := rfl

/-- Every entry of `Papers.arxiv_2103_12914.overlappingFiveShifts` is rational. -/
theorem overlappingFiveShifts_mem_range_ratCast (i : Fin 3) :
    overlappingFiveShifts i ∈ Set.range ((↑) : ℚ → ℝ) := by
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨4 / 5, by push_cast; norm_num⟩
  · exact ⟨4, by push_cast; norm_num⟩

/-- Every entry of `Papers.arxiv_2103_12914.overlappingFiveShifts` lies in $[0, 5 - 1]$. -/
theorem overlappingFiveShifts_mem_Icc (i : Fin 3) :
    overlappingFiveShifts i ∈ Set.Icc (0 : ℝ) ((5 : ℝ) - 1) := by
  fin_cases i
  · simp only [Fin.zero_eta, overlappingFiveShifts_zero, mem_Icc]; norm_num
  · simp only [Fin.mk_one, overlappingFiveShifts_one, mem_Icc]; norm_num
  · simp only [Fin.reduceFinMk, overlappingFiveShifts_two, mem_Icc]; norm_num

/-- The attractor `Papers.arxiv_2103_12914.overlappingFiveAttractor` is contained in $[0, 1]$. -/
theorem overlappingFiveAttractor_subset_Icc :
    overlappingFiveAttractor ⊆ Set.Icc (0 : ℝ) 1 :=
  homogeneousAffineAttractor_subset_Icc (by decide : 2 ≤ 5) overlappingFiveShifts_mem_Icc

/-- The left endpoint $0$ belongs to `Papers.arxiv_2103_12914.overlappingFiveAttractor`. -/
theorem zero_mem_overlappingFiveAttractor : (0 : ℝ) ∈ overlappingFiveAttractor := by
  have hmem := simCodingMap_homogeneousAffineIFS_mem (by decide : 2 ≤ 5) overlappingFiveShifts
    (fun _ ↦ (0 : Fin 3))
  have heq := mul_pow_simCodingMap_homogeneousAffineIFS_eq (by decide : 2 ≤ 5)
    overlappingFiveShifts (fun _ ↦ (0 : Fin 3)) 1
  simp only [Nat.cast_ofNat, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    pow_zero, one_mul, overlappingFiveShifts_zero, zero_add] at heq
  have hz : simCodingMap (homogeneousAffineIFS 5 overlappingFiveShifts)
      (fun _ ↦ (0 : Fin 3)) = 0 := by linarith
  rwa [overlappingFiveAttractor_def, ← hz]

/-- The nonzero right endpoint $1$ belongs to `Papers.arxiv_2103_12914.overlappingFiveAttractor \
{0}`. -/
theorem one_mem_overlappingFiveAttractor_diff_zero :
    (1 : ℝ) ∈ overlappingFiveAttractor \ {0} := by
  refine ⟨?_, by norm_num⟩
  have hmem := simCodingMap_homogeneousAffineIFS_mem (by decide : 2 ≤ 5) overlappingFiveShifts
    (fun _ ↦ (2 : Fin 3))
  have heq := mul_pow_simCodingMap_homogeneousAffineIFS_eq (by decide : 2 ≤ 5)
    overlappingFiveShifts (fun _ ↦ (2 : Fin 3)) 1
  simp only [Nat.cast_ofNat, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    pow_zero, one_mul, overlappingFiveShifts_two] at heq
  have hone : simCodingMap (homogeneousAffineIFS 5 overlappingFiveShifts)
      (fun _ ↦ (2 : Fin 3)) = 1 := by linarith
  rwa [overlappingFiveAttractor_def, ← hone]

/-- Exact second-level composition overlap $f_0 \circ f_2 = f_1 \circ f_0$ (both equal to $x \mapsto
(x + 4) / 25$) for `Papers.arxiv_2103_12914.homogeneousAffineIFS 5 overlappingFiveShifts`. -/
theorem overlappingFiveIFS_exact_overlap :
    homogeneousAffineIFS 5 overlappingFiveShifts 0 ∘
        homogeneousAffineIFS 5 overlappingFiveShifts 2 =
      homogeneousAffineIFS 5 overlappingFiveShifts 1 ∘
        homogeneousAffineIFS 5 overlappingFiveShifts 0 := by
  ext x
  simp only [Function.comp_apply, homogeneousAffineIFS_apply, overlappingFiveShifts_zero,
    overlappingFiveShifts_one, overlappingFiveShifts_two]
  ring

/-- First-level branch overlap on the attractor: $f_0(K) \cap f_1(K)$ is nonempty for
$K = \mathrm{overlappingFiveAttractor}$. -/
theorem nonempty_inter_branches_overlappingFiveAttractor :
    (homogeneousAffineIFS 5 overlappingFiveShifts 0 '' overlappingFiveAttractor ∩
      homogeneousAffineIFS 5 overlappingFiveShifts 1 '' overlappingFiveAttractor).Nonempty := by
  let f := homogeneousAffineIFS 5 overlappingFiveShifts
  have hx0 : (0 : ℝ) ∈ overlappingFiveAttractor := zero_mem_overlappingFiveAttractor
  have hx2 : f 2 0 ∈ overlappingFiveAttractor := by
    rw [overlappingFiveAttractor_def] at hx0 ⊢
    exact image_homogeneousAffineAttractor_subset (by decide : 2 ≤ 5) overlappingFiveShifts 2
      ⟨0, hx0, rfl⟩
  have hx00 : f 0 0 ∈ overlappingFiveAttractor := by
    rw [overlappingFiveAttractor_def] at hx0 ⊢
    exact image_homogeneousAffineAttractor_subset (by decide : 2 ≤ 5) overlappingFiveShifts 0
      ⟨0, hx0, rfl⟩
  exact ⟨f 0 (f 2 0), ⟨f 2 0, hx2, rfl⟩,
    ⟨f 0 0, hx00, (congrFun overlappingFiveIFS_exact_overlap 0).symm⟩⟩

/-- Because $f_0 \circ f_2 = f_1 \circ f_0$, the three-branch IFS
`Papers.arxiv_2103_12914.homogeneousAffineIFS 5 overlappingFiveShifts` fails the Open Set
Condition. -/
theorem not_satisfiesOSC_overlappingFiveIFS :
    ¬ SatisfiesOSC (homogeneousAffineIFS 5 overlappingFiveShifts) := by
  rw [satisfiesOSC_iff]
  rintro ⟨U, _, _, ⟨u, hu⟩, hmaps, hdisj⟩
  let f := homogeneousAffineIFS 5 overlappingFiveShifts
  have hu2 : f 2 u ∈ U := hmaps 2 ⟨u, hu, rfl⟩
  have hu0 : f 0 u ∈ U := hmaps 0 ⟨u, hu, rfl⟩
  exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1))
    ⟨f 2 u, hu2, rfl⟩ ⟨f 0 u, hu0, (congrFun overlappingFiveIFS_exact_overlap u).symm⟩

/-- `Papers.arxiv_2103_12914.overlappingFiveAttractor` has Lebesgue measure zero. -/
theorem volume_overlappingFiveAttractor_eq_zero :
    MeasureTheory.volume overlappingFiveAttractor = 0 := by
  rw [overlappingFiveAttractor_def]
  exact volume_homogeneousAffineAttractor_eq_zero_of_card_lt (by decide : 2 ≤ 5)
    overlappingFiveShifts (by decide)

/-- `Papers.arxiv_2103_12914.overlappingFiveAttractor` is nowhere dense in the subspace $[0, 1]$.
-/
theorem isNowhereDense_preimage_Icc_overlappingFiveAttractor :
    IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' overlappingFiveAttractor) := by
  rw [isNowhereDense_preimage_Icc_iff overlappingFiveAttractor_subset_Icc,
    overlappingFiveAttractor_def]
  exact isNowhereDense_homogeneousAffineAttractor_of_card_lt (by decide : 2 ≤ 5)
    overlappingFiveShifts (by decide)

/-- Hausdorff dimension lower bound $\log 2 / \log 5 \le \dim_{\mathrm{H}}(K)$ for
$K = \mathrm{overlappingFiveAttractor}$. -/
theorem le_dimH_overlappingFiveAttractor :
    ENNReal.ofReal (Real.log 2 / Real.log 5) ≤ dimH overlappingFiveAttractor := by
  let idx : Fin 2 → Fin 3 := ![0, 2]
  let T : Fin 2 → ℝ → ℝ := fun i ↦ homogeneousAffineIFS 5 overlappingFiveShifts (idx i)
  have hlog : -Real.log (2 : ℕ) / Real.log ((1 : ℝ) / 5) = Real.log 2 / Real.log 5 := by
    rw [Nat.cast_ofNat, one_div, Real.log_inv, neg_div_neg_eq]
  have hslope : ∀ (i : Fin 2) (u v : ℝ), T i u - T i v = ((1 : ℝ) / 5) * (u - v) := by
    intro i u v
    simp only [T, homogeneousAffineIFS_apply]
    ring
  rw [← hlog]
  refine le_dimH_of_affine_ifs le_rfl (by norm_num) (by norm_num) hslope
    (fun i ↦ by
      fin_cases i
      · simp only [T, idx, Fin.zero_eta, Matrix.cons_val_zero, homogeneousAffineIFS_apply,
          overlappingFiveShifts_zero]; norm_num
      · simp only [T, idx, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          homogeneousAffineIFS_apply, overlappingFiveShifts_two]; norm_num)
    (fun i ↦ by
      fin_cases i
      · simp only [T, idx, Fin.zero_eta, Matrix.cons_val_zero, homogeneousAffineIFS_apply,
          overlappingFiveShifts_zero]; norm_num
      · simp only [T, idx, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          homogeneousAffineIFS_apply, overlappingFiveShifts_two]; norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · left
        simp only [T, idx, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          homogeneousAffineIFS_apply, overlappingFiveShifts_zero, overlappingFiveShifts_two]
        norm_num
      · right
        simp only [T, idx, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          homogeneousAffineIFS_apply, overlappingFiveShifts_zero, overlappingFiveShifts_two]
        norm_num
      · exact absurd rfl hij)
    fun α x hx ↦ ?_
  have heval_mem : ∀ (n : ℕ) (β : ℕ → Fin 2), ifsEval T n β 0 ∈ overlappingFiveAttractor := by
    intro n
    induction n with
    | zero =>
      intro β
      simpa only [ifsEval_zero] using zero_mem_overlappingFiveAttractor
    | succ n ih =>
      intro β
      rw [ifsEval_succ_left]
      have hsub := ih (fun k ↦ β (k + 1))
      rw [overlappingFiveAttractor_def] at hsub ⊢
      exact image_homogeneousAffineAttractor_subset (by decide : 2 ≤ 5) overlappingFiveShifts
        (idx (β 0)) ⟨_, hsub, rfl⟩
  have hdist_le : ∀ n : ℕ, dist (ifsEval T n α 0) x ≤ ((1 : ℝ) / 5) ^ n := fun n ↦ by
    obtain ⟨hlo, hhi⟩ := hx n
    have hlen := ifsEval_sub hslope n α 1 0
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have htend0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 5) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ ifsEval T n α 0) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
        (fun _ ↦ dist_nonneg) hdist_le)
  have hclosed : IsClosed overlappingFiveAttractor := by
    rw [overlappingFiveAttractor_def]
    exact (isCompact_homogeneousAffineAttractor (by decide : 2 ≤ 5)
      overlappingFiveShifts).isClosed
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall fun n ↦ heval_mem n α)

/-- `Papers.arxiv_2103_12914.overlappingFiveAttractor` is uncountable. -/
theorem uncountable_overlappingFiveAttractor : ¬ overlappingFiveAttractor.Countable := by
  intro hcount
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2 / Real.log 5) :=
    ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num)))
  have hle := le_dimH_overlappingFiveAttractor
  rw [hcount.dimH_zero] at hle
  exact not_lt_of_ge hle hpos

/-- Joint non-vacuity and irrationality witness on
`Papers.arxiv_2103_12914.overlappingFiveAttractor`: the base-$5$ rational-shift system
`Papers.arxiv_2103_12914.overlappingFiveShifts` fails the Open Set Condition, its attractor
$K$ has Hausdorff dimension at least $\log 2 / \log 5$, is uncountable, and is nowhere dense in
$[0, 1]$, and there exists $t \in (0, 1)$ such that $K - t$, $K + t$, $(K \setminus \{0\}) / t$,
and $(1 / t) (K \setminus \{0\})$ all consist solely of irrational numbers. -/
theorem exists_overlapping_selfSimilar_irrational_shifts :
    ¬ SatisfiesOSC (homogeneousAffineIFS 5 overlappingFiveShifts) ∧
      ENNReal.ofReal (Real.log 2 / Real.log 5) ≤ dimH overlappingFiveAttractor ∧
      ¬ overlappingFiveAttractor.Countable ∧
      IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' overlappingFiveAttractor) ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        ((· - t) '' overlappingFiveAttractor) ⊆ {y : ℝ | Irrational y} ∧
        ((· + t) '' overlappingFiveAttractor) ⊆ {y : ℝ | Irrational y} ∧
        ((· / t) '' (overlappingFiveAttractor \ {0})) ⊆ {y : ℝ | Irrational y} ∧
        (((1 / t) * ·) '' (overlappingFiveAttractor \ {0})) ⊆ {y : ℝ | Irrational y} := by
  refine ⟨not_satisfiesOSC_overlappingFiveIFS, le_dimH_overlappingFiveAttractor,
    uncountable_overlappingFiveAttractor, isNowhereDense_preimage_Icc_overlappingFiveAttractor, ?_⟩
  obtain ⟨t, ht, ht_norm, _⟩ := Real.exists_mem_Ioo_isNormalInBase_and_inv (by decide : 1 < 5)
  have ht_univ : Real.HasUniversalDigits 5 t :=
    ht_norm.hasUniversalDigits_of_mem_Ico (Set.Ioo_subset_Ico_self ht)
  have hnd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      homogeneousAffineAttractor (by decide : 2 ≤ 5) overlappingFiveShifts) := by
    rw [← overlappingFiveAttractor_def]
    exact isNowhereDense_preimage_Icc_overlappingFiveAttractor
  obtain ⟨hsub, hadd, hdiv⟩ := homogeneousAffineAttractor_sub_add_div_subset_irrational
    (by decide : 3 ≤ 5) overlappingFiveShifts_mem_range_ratCast overlappingFiveShifts_mem_Icc
    hnd ht ht_univ
  have ht_inv_gt : 1 < 1 / t := one_lt_one_div ht.1 ht.2
  have ht_inv_univ : Real.HasUniversalDigits 5 (1 / (1 / t)) := by
    rwa [one_div_one_div]
  have hmul := homogeneousAffineAttractor_mul_subset_irrational (by decide : 3 ≤ 5)
    overlappingFiveShifts_mem_range_ratCast overlappingFiveShifts_mem_Icc hnd ht_inv_gt ht_inv_univ
  rw [← overlappingFiveAttractor_def] at hsub hadd hdiv hmul
  exact ⟨t, ht, hsub, hadd, hdiv, hmul⟩

/-- Explicit overlapping self-similar attractor consisting solely of irrational numbers: there
exists $t \in (0, 1)$ such that the translated three-branch base-$5$ system
$g_i(y) = (y + a_i + 4 t) / 5$ ($a = (0, 4 / 5, 4)$) fails the Open Set Condition and its compact
attractor $K_t$ is uncountable, satisfies $\dim_{\mathrm{H}}(K_t) \ge \log 2 / \log 5$, and
contains only irrational numbers. -/
theorem exists_overlapping_selfSimilar_attractor_subset_irrational :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ¬ SatisfiesOSC
          (homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t)) ∧
        ENNReal.ofReal (Real.log 2 / Real.log 5) ≤
          dimH (homogeneousAffineAttractor (by decide : 2 ≤ 5)
            (fun i ↦ overlappingFiveShifts i + 4 * t)) ∧
        ¬ (homogeneousAffineAttractor (by decide : 2 ≤ 5)
            (fun i ↦ overlappingFiveShifts i + 4 * t)).Countable ∧
        homogeneousAffineAttractor (by decide : 2 ≤ 5)
          (fun i ↦ overlappingFiveShifts i + 4 * t) ⊆ {y : ℝ | Irrational y} := by
  obtain ⟨_, _, _, _, t, ht, _, hadd, _, _⟩ := exists_overlapping_selfSimilar_irrational_shifts
  have hb_eq : (fun i ↦ overlappingFiveShifts i + 4 * t) =
      fun i ↦ overlappingFiveShifts i + (((5 : ℕ) : ℝ) - 1) * t := by
    ext i; push_cast; ring
  have hK_eq : homogeneousAffineAttractor (by decide : 2 ≤ 5)
      (fun i ↦ overlappingFiveShifts i + 4 * t) = (· + t) '' overlappingFiveAttractor := by
    rw [hb_eq, homogeneousAffineAttractor_add_mul_sub_one_eq_image_add,
      overlappingFiveAttractor_def]
  have hoverlap : ∀ u : ℝ,
      homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t) 0
          (homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t) 2 u) =
        homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t) 1
          (homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t) 0 u) := fun u ↦ by
    simp only [homogeneousAffineIFS_apply, overlappingFiveShifts_zero, overlappingFiveShifts_one,
      overlappingFiveShifts_two]
    ring
  have hnosc : ¬ SatisfiesOSC
      (homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t)) := by
    rw [satisfiesOSC_iff]
    rintro ⟨U, _, _, ⟨u, hu⟩, hmaps, hdisj⟩
    let g := homogeneousAffineIFS 5 (fun i ↦ overlappingFiveShifts i + 4 * t)
    exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1))
      ⟨g 2 u, hmaps 2 ⟨u, hu, rfl⟩, rfl⟩ ⟨g 0 u, hmaps 0 ⟨u, hu, rfl⟩, (hoverlap u).symm⟩
  have hisom : Isometry (· + t : ℝ → ℝ) := isometry_add_right t
  have hdim : ENNReal.ofReal (Real.log 2 / Real.log 5) ≤
      dimH (homogeneousAffineAttractor (by decide : 2 ≤ 5)
        (fun i ↦ overlappingFiveShifts i + 4 * t)) := by
    rw [hK_eq, hisom.dimH_image]
    exact le_dimH_overlappingFiveAttractor
  refine ⟨t, ht, hnosc, hdim, fun hcount ↦ ?_, hK_eq ▸ hadd⟩
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2 / Real.log 5) :=
    ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num)))
  rw [hcount.dimH_zero] at hdim
  exact not_lt_of_ge hdim hpos

end OverlappingFiveWitness

end Papers.arxiv_2103_12914
