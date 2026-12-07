module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Kartun-Giles, Kostas Koufos,
   Nicolas Privault, "Connectivity of 1d random geometric graphs", arXiv:2105.07731 (v2),
   https://arxiv.org/abs/2105.07731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2105_07731.GeneratingSeries
public import Papers.arxiv_2105_07731.LatticePaths

import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice-Path Enumeration Formulas for Multi-Hop Path Counts and Generating Functions

This module formalizes under standard Lean axioms the exact combinatorial probability mass
function and probability generating function formulas for multi-hop path counts via
multidimensional box lattice paths, restricted partition sequences, and partition degeneracies,
together with three-hop Gaussian $q$-binomial specializations, the four-hop $[4 \times 4 \times 4]$
worked benchmark, and the boundary analysis at $k = 2$ (`arXiv:2105.07731v2`).

## Main declarations (`namespace Papers.arxiv_2105_07731`)

- `prefixCounts`, `partitionDegeneracy`, `partitionDegeneracy_eq_prod_count`:
  prefix lens-count projection $(m_1, \dots, m_{k-2})$ and the binomial-product partition
  degeneracy of a prefix path and final adjacent face path.
- `card_boxLatticePaths_pathVolume_eq`, `kHopPMFFormula`,
  `kHopPMFFormula_eq_sum_partitionDegeneracy`, `uniform_boxLatticePaths_pmf_eq`:
  exact integer and normalized probability mass function formulas for the enclosed hypervolume of a
  uniformly chosen lattice path in `boxLatticePaths m` for $k \ge 3$.
- `pathVolume_le_prod`, `kHopPMFFormula_nonneg`, `kHopPMFFormula_eq_zero_of_gt_prod`,
  `sum_kHopPMFFormula_eq_one`, `kHopPMFFormula_le_one`:
  sharp hypervolume upper bound $\prod_i m_i$, nonnegativity, support vanishing above the box
  volume, and total mass normalization to $1$.
- `kHopPGFFormula`, `series_sum_prod_negBinom_eq_mk`,
  `kHopPGFFormula_eq_sum_kHopPMFFormula`, `uniform_boxLatticePaths_pgf_eq`,
  `kHopPGFFormula_one`, `kHopPGFFormula_zero`:
  formal power series coefficient-extraction formula for the probability generating function for
  $k \ge 3$, negative-binomial series expansion, equivalence with the polynomial expansion of
  `kHopPMFFormula` and the normalized path-volume sum, and evaluations at $q = 1$ and $q = 0$.
- `kHopPMFFormula_three_eq_sum_filter`, `kHopPMFFormula_three_eq_card_div`,
  `kHopPGFFormula_three_eq_coeffExtract`, `kHopPGFFormula_three_eq_qBinom`,
  `kHopPMFFormula_four_example_pos`, `kHopPMFFormula_four_example_lt_one`:
  three-hop ($k = 3$) reductions to $2$-dimensional Ferrers area counts and normalized Gaussian
  $q$-binomial coefficients $\binom{m_1 + m_2}{m_1}_q / \binom{m_1 + m_2}{m_1}$, plus strict
  nontriviality $0 < \mathbb{P}(\sigma_4 = 20) < 1$ on $m = (4, 4, 4)$.
- `one_le_coeffExtract_prod_negBinom_of_zero`, `lt_coeffExtract_prod_negBinom_of_mem_Ioo`,
  `pos_constantCoeff_two_hop_pgf_poly`, `two_hop_pgf_formula_discrepancy`:
  boundary analysis showing that for $m_1 \ge 1$ and $S_0 = 0$, the coefficient-extraction product
  carries a strictly positive $q^0$ constant term and strictly exceeds $q^{m_1}$ on $q \in (0, 1)$.

## Source correspondence (`1d.tex`, `arXiv:2105.07731v2`)

- Section 2.2 (Theorem 1, Eq. (2.6), `1d.tex:232-238`) and Section 4.1.3 (Eq. (4.9),
  `1d.tex:581-583`): `prefixCounts`, `partitionDegeneracy`, `partitionDegeneracy_eq_prod_count`,
  `card_boxLatticePaths_pathVolume_eq`, `kHopPMFFormula`,
  `kHopPMFFormula_eq_sum_partitionDegeneracy`, `uniform_boxLatticePaths_pmf_eq`,
  `pathVolume_le_prod`, `kHopPMFFormula_nonneg`, `kHopPMFFormula_eq_zero_of_gt_prod`,
  `sum_kHopPMFFormula_eq_one`.
- Section 2.2 (Theorem 2, Eq. (2.7), `1d.tex:242-251`) and Section 4.2 (Eq. (4.11),
  `1d.tex:636-643`): `kHopPGFFormula`, `series_sum_prod_negBinom_eq_mk`,
  `kHopPGFFormula_eq_sum_kHopPMFFormula`, `uniform_boxLatticePaths_pgf_eq`, `kHopPGFFormula_one`.
- Section 2.3 (Corollaries 1--2, Eqs. (2.8)--(2.9), `1d.tex:256-268`) and Section 3.4
  (`1d.tex:471-485`): `kHopPMFFormula_three_eq_sum_filter`, `kHopPMFFormula_three_eq_card_div`,
  `kHopPGFFormula_three_eq_coeffExtract`, `kHopPGFFormula_three_eq_qBinom`,
  `kHopPMFFormula_four_example_pos`, `kHopPMFFormula_four_example_lt_one`.

## Formalization Notes

- In Theorem 2 (`1d.tex:242-250`), the statement writes $k \ge 2$ for the general
  coefficient-extraction generating function Eq. (2.7), whereas the objects $\mathcal{M}_{k-2}$
  and $m_{k-2}$ require $k \ge 3$ (just as in Theorem 1). Moreover, conditioned on $m_1 \ge 1$
  vertices in the single lens $L_1$ when $k = 2$, every vertex in $L_1$ lies within $r_0$ of both
  $0$ and $1$, so $\sigma_2 = m_1$ and $\mathbb{E}[q^{\sigma_2}] = q^{m_1}$, whereas any
  evaluation of the $[u^{m_1}]$ negative-binomial product with $S_0 = 0$ has a strictly positive
  $q^0$ term and satisfies $\ge 1 > q^{m_1}$ for all $q \in (0, 1)$
  (`two_hop_pgf_formula_discrepancy`). The formula holds sharply for all $k \ge 3$
  (`uniform_boxLatticePaths_pgf_eq`).
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2105_07731

/-! ### 1. Exact Combinatorial Enumeration for $k \ge 3$ -/

/-- Prefix box-dimension tuple $(m_0, \dots, m_{k - 3})$ of the first $k - 2$ coordinates of a
$(k - 1)$-dimensional step-count vector `m` for $k \ge 3$. -/
@[expose] def prefixCounts {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) : Fin (k - 2) → ℕ :=
  fun i ↦ m ⟨i.1, by omega⟩

/-- Explicit definition of `prefixCounts`. -/
theorem prefixCounts_def {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) :
    prefixCounts hk m = fun i ↦ m ⟨i.1, by omega⟩ := rfl

/-- Coordinatewise evaluation of `prefixCounts hk m` at `i : Fin (k - 2)`. -/
@[simp, grind =]
theorem prefixCounts_apply {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (i : Fin (k - 2)) :
    prefixCounts hk m i = m ⟨i.1, by omega⟩ := rfl

/-- Binomial-product partition degeneracy counting $(k - 1)$-dimensional lattice paths in box `m`
with prescribed $(k - 2)$-dimensional prefix projection `w₀` and final adjacent $2$-dimensional
face projection `w₂` for $k \ge 3$. -/
@[expose] def partitionDegeneracy {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ)
    (w₀ : List (Fin (k - 2))) (w₂ : List (Fin 2)) : ℕ :=
  ∏ r ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
    Nat.choose
      ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0 +
        ∑ l : Fin (k - 3),
          (partMult (m ⟨k - 3, by omega⟩)
            (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD r 0)
      ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0)

/-- Explicit unfolding of `partitionDegeneracy` in terms of `partMult` entries. -/
theorem partitionDegeneracy_def {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ)
    (w₀ : List (Fin (k - 2))) (w₂ : List (Fin 2)) :
    partitionDegeneracy hk m w₀ w₂ =
      ∏ r ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
        Nat.choose
          ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0 +
            ∑ l : Fin (k - 3),
              (partMult (m ⟨k - 3, by omega⟩)
                (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD r 0)
          ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0) := rfl

/-- Equivalence of `partitionDegeneracy` with the product of binomial coefficients expressed
directly via `List.count r` on `ferrersSeq2D w₂` and the complementary Ferrers sequences of `w₀`. -/
theorem partitionDegeneracy_eq_prod_count {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ)
    (w₀ : List (Fin (k - 2))) (w₂ : List (Fin 2)) :
    partitionDegeneracy hk m w₀ w₂ =
      ∏ r ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
        Nat.choose
          ((ferrersSeq2D w₂).count r +
            ∑ l : Fin (k - 3),
              (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀).count r)
          ((ferrersSeq2D w₂).count r) := by
  rw [partitionDegeneracy_def]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ m ⟨k - 3, by omega⟩ := by
    rw [Finset.mem_range] at hr
    omega
  rw [getD_partMult (ferrersSeq2D w₂) hr_le]
  have hsum :
      (∑ l : Fin (k - 3),
        (partMult (m ⟨k - 3, by omega⟩)
          (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD r 0) =
      ∑ l : Fin (k - 3),
        (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀).count r :=
    Finset.sum_congr rfl fun l _ ↦ getD_partMult _ hr_le
  rw [hsum]

/-- Every partition degeneracy is strictly positive ($\ge 1$). -/
theorem partitionDegeneracy_pos {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ)
    (w₀ : List (Fin (k - 2))) (w₂ : List (Fin 2)) :
    0 < partitionDegeneracy hk m w₀ w₂ := by
  rw [partitionDegeneracy_def]
  exact Finset.prod_pos fun r _ ↦ Nat.choose_pos (Nat.le_add_right _ _)

/-- **Exact Combinatorial Path-Volume Count Formula**: for $k \ge 3$, `m : Fin (k - 1) → ℕ`, and
`n : ℕ`, the number of lattice paths in `boxLatticePaths m` enclosing hypervolume `n` equals the
double sum of `partitionDegeneracy hk m w₀ w₂` over prefix paths `w₀` and final-face paths `w₂`
whose restricted partition dot product equals `n`. -/
theorem card_boxLatticePaths_pathVolume_eq {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    ((boxLatticePaths m).filter fun w ↦ pathVolume m w = n).card =
      ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
        ∑ w₂ ∈ (boxLatticePaths ![m ⟨k - 3, by omega⟩, m ⟨k - 2, by omega⟩]).filter
            (fun w₂ ↦ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
              (partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)) = n),
          partitionDegeneracy hk m w₀ w₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpref : prefixCounts hk m = Fin.init m := by
    ext i
    rfl
  let a : Fin (d + 2) := (Fin.last d).castSucc
  let b : Fin (d + 2) := Fin.last (d + 1)
  have hab : a ≠ b := Fin.castSucc_ne_last (Fin.last d)
  have ha : (⟨d + 3 - 3, by omega⟩ : Fin (d + 2)) = a := Fin.ext rfl
  have hb : (⟨d + 3 - 2, by omega⟩ : Fin (d + 2)) = b := Fin.ext rfl
  rw [hpref, ha, hb]
  let S : Finset (List (Fin (d + 2))) := (boxLatticePaths m).filter fun w ↦ pathVolume m w = n
  let B₀ := boxLatticePaths (Fin.init m)
  let B₂ := boxLatticePaths ![m a, m b]
  let φ : List (Fin (d + 2)) → List (Fin (d + 1)) × List (Fin 2) :=
    fun w ↦ (initProjection w, faceProjection a b w)
  have hmaps : ∀ w ∈ S, φ w ∈ B₀ ×ˢ B₂ := by
    intro w hw
    have hwm : w ∈ boxLatticePaths m := (Finset.mem_filter.mp hw).1
    exact Finset.mem_product.mpr
      ⟨initProjection_mem_boxLatticePaths hwm, faceProjection_mem_boxLatticePaths hab hwm⟩
  have hvol_eq : ∀ w ∈ boxLatticePaths m,
      pathVolume m w =
        seqDot (restrictedPartSeq (Fin.init m) (initProjection w))
          (partMult (m a) (ferrersSeq2D (faceProjection a b w))) := by
    intro w hwm
    rw [pathVolume_eq_seqDot (Nat.succ_pos d) hwm]
    have ha' : (⟨d + 1 - 1, by omega⟩ : Fin (d + 2)) = a := Fin.ext rfl
    rw [ha', ferrersSeq_eq_faceProjection hab w, ← ferrersSeq2D_def]
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun w₀ hw₀ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
  by_cases hdot :
      seqDot (restrictedPartSeq (Fin.init m) w₀) (partMult (m a) (ferrersSeq2D w₂)) = n
  · rw [ite_eq_left hdot]
    have hfib_eq :
        S.filter (fun w ↦ φ w = (w₀, w₂)) =
          (boxLatticePaths m).filter (fun w ↦ initProjection w = w₀ ∧ faceProjection a b w = w₂) :=
      Finset.ext fun w ↦ by
        simp only [S, φ, Finset.mem_filter, Prod.mk.injEq]
        refine ⟨fun ⟨⟨hwm, _⟩, h1, h2⟩ ↦ ⟨hwm, h1, h2⟩, fun ⟨hwm, h1, h2⟩ ↦ ⟨⟨hwm, ?_⟩, h1, h2⟩⟩
        rw [hvol_eq w hwm, h1, h2, hdot]
    refine (congrArg Finset.card hfib_eq).trans ?_
    dsimp only [a, b]
    rw [card_filter_initProjection_faceProjection_succ hw₀ hw₂,
      partitionDegeneracy_eq_prod_count]
    rfl
  · rw [ite_eq_right hdot, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hφ
    obtain ⟨hwm, hvol⟩ := Finset.mem_filter.mp hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hφ
    rw [hvol_eq w hwm, h1, h2] at hvol
    exact hdot hvol

/-- Exact combinatorial probability mass function formula for observing `n` $k$-hop paths
($k \ge 3$) given intermediate lens vertex counts `m : Fin (k - 1) → ℕ`. -/
@[irreducible] noncomputable def kHopPMFFormula {k : ℕ} (hk : 3 ≤ k)
    (m : Fin (k - 1) → ℕ) (n : ℕ) : ℝ :=
  (1 / (Nat.multinomial Finset.univ m : ℝ)) *
    ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
      ∑ w₂ ∈ (boxLatticePaths ![m ⟨k - 3, by omega⟩, m ⟨k - 2, by omega⟩]).filter
          (fun w₂ ↦ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
            (partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)) = n),
        ∏ r ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
          (Nat.choose
            ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0 +
              ∑ l : Fin (k - 3),
                (partMult (m ⟨k - 3, by omega⟩)
                  (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD r 0)
            ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0) : ℝ)

/-- Explicit unfolding of `kHopPMFFormula` in its expanded binomial-product form. -/
theorem kHopPMFFormula_def {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    kHopPMFFormula hk m n =
      (1 / (Nat.multinomial Finset.univ m : ℝ)) *
        ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
          ∑ w₂ ∈ (boxLatticePaths ![m ⟨k - 3, by omega⟩, m ⟨k - 2, by omega⟩]).filter
              (fun w₂ ↦ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
                (partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)) = n),
            ∏ r ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
              (Nat.choose
                ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0 +
                  ∑ l : Fin (k - 3),
                    (partMult (m ⟨k - 3, by omega⟩)
                      (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD r 0)
                ((partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)).getD r 0) : ℝ) := by
  unfold kHopPMFFormula; rfl

/-- Representation of `kHopPMFFormula` as the normalized double sum of `partitionDegeneracy`. -/
theorem kHopPMFFormula_eq_sum_partitionDegeneracy {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ)
    (n : ℕ) :
    kHopPMFFormula hk m n =
      (1 / (Nat.multinomial Finset.univ m : ℝ)) *
        ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
          ∑ w₂ ∈ (boxLatticePaths ![m ⟨k - 3, by omega⟩, m ⟨k - 2, by omega⟩]).filter
              (fun w₂ ↦ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
                (partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)) = n),
            (partitionDegeneracy hk m w₀ w₂ : ℝ) := by
  rw [kHopPMFFormula_def]
  congr 1
  refine Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [partitionDegeneracy_def, Nat.cast_prod]

/-- **Uniform Lattice-Path Hypervolume Mass Identity**: for $k \ge 3$, the fraction of box lattice
paths in `boxLatticePaths m` with enclosed hypervolume `n` equals `kHopPMFFormula hk m n`. -/
theorem uniform_boxLatticePaths_pmf_eq {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    (((boxLatticePaths m).filter fun w ↦ pathVolume m w = n).card : ℝ) /
        (Nat.multinomial Finset.univ m : ℝ) =
      kHopPMFFormula hk m n := by
  rw [card_boxLatticePaths_pathVolume_eq hk m n, kHopPMFFormula_eq_sum_partitionDegeneracy]
  simp only [Nat.cast_sum]
  ring

/-- The enclosed hypervolume `pathVolume m w` of any path in box `m : Fin d → ℕ` is at most the
total box volume $\prod_{i : \mathrm{Fin}\, d} m_i$. -/
theorem pathVolume_le_prod {d : ℕ} (m : Fin d → ℕ) (w : List (Fin d)) :
    pathVolume m w ≤ ∏ i : Fin d, m i := by
  rw [pathVolume_def, cellsUnderPath_def]
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Fintype.card_piFinset]

/-- Nonnegativity of `kHopPMFFormula` for all $k \ge 3$, `m`, and `n`. -/
theorem kHopPMFFormula_nonneg {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    0 ≤ kHopPMFFormula hk m n := by
  rw [← uniform_boxLatticePaths_pmf_eq]
  positivity

/-- Vanishing of `kHopPMFFormula hk m n` whenever $n$ strictly exceeds the maximum possible box
hypervolume $\prod_i m_i$. -/
theorem kHopPMFFormula_eq_zero_of_gt_prod {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) {n : ℕ}
    (hn : (∏ i : Fin (k - 1), m i) < n) :
    kHopPMFFormula hk m n = 0 := by
  rw [← uniform_boxLatticePaths_pmf_eq]
  have hemp : ((boxLatticePaths m).filter fun w ↦ pathVolume m w = n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hvol
    have hle := pathVolume_le_prod m w
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Total probability normalization: summing `kHopPMFFormula hk m n` over
$0 \le n \le \prod_i m_i$ yields $1$. -/
theorem sum_kHopPMFFormula_eq_one {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) :
    ∑ n ∈ Finset.range ((∏ i : Fin (k - 1), m i) + 1), kHopPMFFormula hk m n = 1 := by
  simp_rw [← uniform_boxLatticePaths_pmf_eq, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
    ← Nat.cast_sum]
  have hmaps : ∀ w ∈ boxLatticePaths m,
      pathVolume m w ∈ Finset.range ((∏ i : Fin (k - 1), m i) + 1) :=
    fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (pathVolume_le_prod m w))
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, card_boxLatticePaths]
  have hpos : (0 : ℝ) < (Nat.multinomial Finset.univ m : ℝ) := by
    exact_mod_cast Nat.multinomial_pos Finset.univ m
  exact div_self (ne_of_gt hpos)

/-- Upper bound `kHopPMFFormula hk m n ≤ 1` for all $k \ge 3$, `m`, and `n`. -/
theorem kHopPMFFormula_le_one {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (n : ℕ) :
    kHopPMFFormula hk m n ≤ 1 := by
  rw [← uniform_boxLatticePaths_pmf_eq]
  have hpos : (0 : ℝ) < (Nat.multinomial Finset.univ m : ℝ) := by
    exact_mod_cast Nat.multinomial_pos Finset.univ m
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le (boxLatticePaths m) _).trans (card_boxLatticePaths m).le

/-! ### 2. Exact Generating Function Identity for $k \ge 3$ -/

private theorem count_zero_replicate_one_two (k : ℕ) :
    (List.replicate k (1 : Fin 2)).count 0 = 0 := by
  rw [List.count_replicate, ite_eq_right]
  decide

private theorem ferrersSeq2D_replicate_one (k : ℕ) :
    ferrersSeq2D (List.replicate k 1) = List.replicate k 0 := by
  rw [ferrersSeq2D_def]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ferrersSeq_cons]
    simp [ih, List.replicate_succ, (by decide : (1 : Fin 2) ≠ 0)]

private theorem ferrersSeq2D_replicate_append_zero_cons (k : ℕ) (u : List (Fin 2)) :
    ferrersSeq2D (List.replicate k 1 ++ 0 :: u) =
      List.replicate k 0 ++ (ferrersSeq2D u).map (1 + ·) := by
  have hrep := ferrersSeq2D_replicate_one k
  rw [ferrersSeq2D_def] at hrep ⊢
  rw [ferrersSeq_append, hrep, count_zero_replicate_one_two, ferrersSeq_cons]
  simp [(by decide : (0 : Fin 2) ≠ 1)]

private theorem count_zero_map_succ_nat (xs : List ℕ) : (xs.map (1 + ·)).count 0 = 0 := by
  rw [List.count_eq_zero, List.mem_map]
  rintro ⟨_, _, hz⟩
  omega

private theorem count_succ_replicate_zero_append_map_succ (k : ℕ) (xs : List ℕ) (r : ℕ) :
    (List.replicate k 0 ++ xs.map (1 + ·)).count (r + 1) = xs.count r := by
  have hinj : Function.Injective (1 + · : ℕ → ℕ) := fun x y (h : 1 + x = 1 + y) ↦ by omega
  rw [List.count_append, List.count_replicate, show r + 1 = 1 + r by omega,
    List.count_map_of_injective _ _ hinj, ite_eq_right (by simp; omega), zero_add]

private theorem eq_replicate_one_of_count_zero_two {w : List (Fin 2)} (hw : w.count 0 = 0) :
    w = List.replicate (w.count 1) 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    fin_cases x
    · simp at hw
    · simp only [Fin.mk_one, List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hw
      rw [Fin.mk_one, List.count_cons_self, List.replicate_succ, ← ih hw]

private theorem split_first_zero_two :
    ∀ {w : List (Fin 2)}, 0 < w.count 0 →
      ∃ (k : ℕ) (u : List (Fin 2)), w = List.replicate k 1 ++ 0 :: u
  | [], h => by simp at h
  | x :: w, h => by
    fin_cases x
    · exact ⟨0, w, rfl⟩
    · simp only [Fin.mk_one, List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
      obtain ⟨k, u, rfl⟩ := split_first_zero_two h
      exact ⟨k + 1, u, by simp [List.replicate_succ]⟩

private theorem ferrersSeq2D_count_inj :
    ∀ (M : ℕ) {w₁ w₂ : List (Fin 2)}, w₁.count 0 = M → w₂.count 0 = M →
      (∀ r : Fin (M + 1), (ferrersSeq2D w₁).count r.1 = (ferrersSeq2D w₂).count r.1) → w₁ = w₂
  | 0, w₁, w₂, hw₁, hw₂, hcnt => by
    have heq₁ := eq_replicate_one_of_count_zero_two hw₁
    have heq₂ := eq_replicate_one_of_count_zero_two hw₂
    have h0 := hcnt 0
    rw [Fin.val_zero] at h0
    conv_lhs at h0 => rw [heq₁, ferrersSeq2D_replicate_one, List.count_replicate_self]
    conv_rhs at h0 => rw [heq₂, ferrersSeq2D_replicate_one, List.count_replicate_self]
    rw [heq₁, heq₂, h0]
  | M + 1, w₁, w₂, hw₁, hw₂, hcnt => by
    obtain ⟨k₁, u₁, rfl⟩ := split_first_zero_two (by omega : 0 < w₁.count 0)
    obtain ⟨k₂, u₂, rfl⟩ := split_first_zero_two (by omega : 0 < w₂.count 0)
    have hu₁ : u₁.count 0 = M := by
      simp only [List.count_append, count_zero_replicate_one_two, zero_add,
        List.count_cons_self] at hw₁
      omega
    have hu₂ : u₂.count 0 = M := by
      simp only [List.count_append, count_zero_replicate_one_two, zero_add,
        List.count_cons_self] at hw₂
      omega
    have h0 := hcnt 0
    simp only [Fin.val_zero, ferrersSeq2D_replicate_append_zero_cons, List.count_append,
      count_zero_map_succ_nat, add_zero, List.count_replicate_self] at h0
    subst h0
    have htl : ∀ i : Fin (M + 1), (ferrersSeq2D u₁).count i.1 = (ferrersSeq2D u₂).count i.1 := by
      intro i
      have hi := hcnt i.succ
      simpa only [Fin.val_succ, ferrersSeq2D_replicate_append_zero_cons,
        count_succ_replicate_zero_append_map_succ] using hi
    rw [ferrersSeq2D_count_inj M hu₁ hu₂ htl]

private theorem sum_getD_eq_list_sum :
    ∀ {K : ℕ} {xs : List ℕ}, xs.length = K →
      (∑ i : Fin K, xs.getD i.1 0) = xs.sum
  | 0, xs, hlen => by
    cases xs <;> simp at hlen ⊢
  | K + 1, [], hlen => by simp at hlen
  | K + 1, x :: xs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [Fin.sum_univ_succ, List.sum_cons]
    have h0 : (x :: xs).getD 0 0 = x := rfl
    have hs : ∀ i : Fin K, (x :: xs).getD i.succ.1 0 = xs.getD i.1 0 := fun _ ↦ rfl
    rw [Fin.val_zero, h0]
    simp_rw [hs]
    exact congrArg (x + ·) (sum_getD_eq_list_sum hlen)

private theorem sum_tupleSum_eq_sum_boxLatticePaths_two {α : Type*} [AddCommMonoid α]
    (M N : ℕ) (G : (Fin (M + 1) → ℕ) → α) :
    (∑ f : {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N}, G f.1) =
      ∑ w₂ ∈ boxLatticePaths ![M, N], G (fun t ↦ (ferrersSeq2D w₂).count t.1) := by
  let φ : {w₂ // w₂ ∈ boxLatticePaths ![M, N]} →
      {f : Fin (M + 1) → ℕ // ∑ t : Fin (M + 1), f t = N} := fun w₂ ↦
    ⟨fun t ↦ (ferrersSeq2D w₂.1).count t.1, by
      have hw0 : w₂.1.count 0 = M := by simpa using (mem_boxLatticePaths.mp w₂.2) 0
      have hw1 : w₂.1.count 1 = N := by simpa using (mem_boxLatticePaths.mp w₂.2) 1
      have hget : (∑ t : Fin (M + 1), (ferrersSeq2D w₂.1).count t.1) =
          ∑ t : Fin (M + 1), (partMult M (ferrersSeq2D w₂.1)).getD t.1 0 :=
        Finset.sum_congr rfl fun t _ ↦
          (getD_partMult (ferrersSeq2D w₂.1) (Nat.le_of_lt_succ t.2)).symm
      have hle : ∀ x ∈ ferrersSeq2D w₂.1, x ≤ M := fun x hx ↦ by
        rw [ferrersSeq2D_def] at hx
        exact (le_count_of_mem_ferrersSeq hx).trans hw0.le
      rw [hget, sum_getD_eq_list_sum (length_partMult M _), sum_partMult_of_le hle,
        ferrersSeq2D_def, length_ferrersSeq, hw1]⟩
  have hinj : Function.Injective φ := fun u₁ u₂ heq ↦ Subtype.ext <|
    ferrersSeq2D_count_inj M
      (by simpa using (mem_boxLatticePaths.mp u₁.2) 0)
      (by simpa using (mem_boxLatticePaths.mp u₂.2) 0)
      (congrFun (congrArg Subtype.val heq))
  have hbij : Function.Bijective φ :=
    ⟨hinj, hinj.surjective_of_finite (boxLatticePathsTwoEquivMult M N)⟩
  rw [← (Equiv.ofBijective φ hbij).sum_comp (fun f ↦ G f.1),
    ← Finset.sum_coe_sort (boxLatticePaths ![M, N])]
  rfl

/-- Exact formal-power-series probability generating function formula for the number of $k$-hop
paths ($k \ge 3$) given intermediate lens vertex counts `m : Fin (k - 1) → ℕ`. -/
noncomputable def kHopPGFFormula {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (q : ℝ) : ℝ :=
  (1 / (Nat.multinomial Finset.univ m : ℝ)) *
    coeffExtract ℝ (m ⟨k - 2, by omega⟩)
      (∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
        ∏ t ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
          (((1 - PowerSeries.C (q ^ (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0) *
                PowerSeries.X : ℝ⟦X⟧) ^
              (1 + ∑ l : Fin (k - 3),
                (partMult (m ⟨k - 3, by omega⟩)
                  (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0))⁻¹))

/-- Explicit unfolding of `kHopPGFFormula`. -/
theorem kHopPGFFormula_def {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    kHopPGFFormula hk m q =
      (1 / (Nat.multinomial Finset.univ m : ℝ)) *
        coeffExtract ℝ (m ⟨k - 2, by omega⟩)
          (∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
            ∏ t ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
              (((1 - PowerSeries.C (q ^ (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0) *
                    PowerSeries.X : ℝ⟦X⟧) ^
                  (1 + ∑ l : Fin (k - 3),
                    (partMult (m ⟨k - 3, by omega⟩)
                      (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0))⁻¹)) := by rfl

/-- Formal power series negative-binomial product expansion inside `kHopPGFFormula`, rewriting each
rational factor $((1 - q^{S_t} u)^{1 + c_t})^{-1} \in \mathbb{R}⟦X⟧$ as its explicit binomial
power series $\sum_{n \ge 0} \binom{n + c_t}{n} q^{n S_t} u^n$. -/
theorem series_sum_prod_negBinom_eq_mk {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    (∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
      ∏ t ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
        (((1 - PowerSeries.C (q ^ (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0) *
              PowerSeries.X : ℝ⟦X⟧) ^
            (1 + ∑ l : Fin (k - 3),
              (partMult (m ⟨k - 3, by omega⟩)
                (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0))⁻¹)) =
      ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
        ∏ t ∈ Finset.range (m ⟨k - 3, by omega⟩ + 1),
          PowerSeries.mk fun n ↦
            (Nat.choose
              (n + ∑ l : Fin (k - 3),
                (partMult (m ⟨k - 3, by omega⟩)
                  (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0) n : ℝ) *
              q ^ (n * (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0) := by
  refine Finset.sum_congr rfl fun w₀ _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  ext n
  rw [coeff_one_sub_C_mul_X_pow_inv, PowerSeries.coeff_mk, ← pow_mul, mul_comm n]

private theorem seqDot_le_prod_of_mem_prefix_face {k : ℕ} (hk : 3 ≤ k) {m : Fin (k - 1) → ℕ}
    {w₀ : List (Fin (k - 2))} (hw₀ : w₀ ∈ boxLatticePaths (prefixCounts hk m))
    {w₂ : List (Fin 2)}
    (hw₂ : w₂ ∈ boxLatticePaths ![m ⟨k - 3, by omega⟩, m ⟨k - 2, by omega⟩]) :
    seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
      (partMult (m ⟨k - 3, by omega⟩) (ferrersSeq2D w₂)) ≤ ∏ i : Fin (k - 1), m i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpref : prefixCounts hk m = Fin.init m := by
    ext i
    rfl
  let a : Fin (d + 2) := (Fin.last d).castSucc
  let b : Fin (d + 2) := Fin.last (d + 1)
  have hab : a ≠ b := Fin.castSucc_ne_last (Fin.last d)
  have ha : (⟨d + 3 - 3, by omega⟩ : Fin (d + 2)) = a := Fin.ext rfl
  have hb : (⟨d + 3 - 2, by omega⟩ : Fin (d + 2)) = b := Fin.ext rfl
  rw [hpref] at hw₀ ⊢
  rw [ha, hb] at hw₂
  rw [ha]
  have hcard := card_filter_initProjection_faceProjection_succ hw₀ hw₂
  have hpos : 0 < ((boxLatticePaths m).filter fun w ↦
      initProjection w = w₀ ∧ faceProjection a b w = w₂).card :=
    hcard.symm ▸ Finset.prod_pos fun r _ ↦ Nat.choose_pos (Nat.le_add_right _ _)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwm, hinit, hface⟩ := Finset.mem_filter.mp hw
  have hvol : pathVolume m w =
      seqDot (restrictedPartSeq (Fin.init m) w₀) (partMult (m a) (ferrersSeq2D w₂)) := by
    rw [pathVolume_eq_seqDot (Nat.succ_pos d) hwm]
    have ha' : (⟨d + 1 - 1, by omega⟩ : Fin (d + 2)) = a := Fin.ext rfl
    rw [ha', hinit, ferrersSeq_eq_faceProjection hab w, hface, ← ferrersSeq2D_def]
  rw [← hvol]
  exact pathVolume_le_prod m w

/-- **Univariate Series Expansion of `kHopPGFFormula`**: for $k \ge 3$, `m : Fin (k - 1) → ℕ`, and
`q : ℝ`, `kHopPGFFormula hk m q` equals the polynomial generating sum
$\sum_{n = 0}^{\prod_i m_i} \mathrm{kHopPMFFormula}(m, n) q^n$. -/
theorem kHopPGFFormula_eq_sum_kHopPMFFormula {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    kHopPGFFormula hk m q =
      ∑ n ∈ Finset.range ((∏ i : Fin (k - 1), m i) + 1), kHopPMFFormula hk m n * q ^ n := by
  let M := m ⟨k - 3, by omega⟩
  let N := m ⟨k - 2, by omega⟩
  rw [kHopPGFFormula_def, map_sum]
  have hstep :
      (∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
        coeffExtract ℝ N
          (∏ t ∈ Finset.range (M + 1),
            (((1 - PowerSeries.C (q ^ (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0) *
                  PowerSeries.X : ℝ⟦X⟧) ^
                (1 + ∑ l : Fin (k - 3),
                  (partMult M (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0))⁻¹))) =
      ∑ w₀ ∈ boxLatticePaths (prefixCounts hk m),
        ∑ n ∈ Finset.range ((∏ i : Fin (k - 1), m i) + 1),
          (∑ w₂ ∈ (boxLatticePaths ![M, N]).filter
              (fun w₂ ↦ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
                (partMult M (ferrersSeq2D w₂)) = n),
            (partitionDegeneracy hk m w₀ w₂ : ℝ)) * q ^ n := by
    refine Finset.sum_congr rfl fun w₀ hw₀ ↦ ?_
    let S : ℕ → ℕ := fun t ↦ (restrictedPartSeq (prefixCounts hk m) w₀).getD t 0
    let c : ℕ → ℕ := fun t ↦
      ∑ l : Fin (k - 3),
        (partMult M (ferrersSeq ⟨k - 3, by omega⟩ ⟨l.1, by omega⟩ w₀)).getD t 0
    rw [coeffExtract_prod_negBinom_field q M N S c,
      sum_tupleSum_eq_sum_boxLatticePaths_two M N
        (fun g ↦ (∏ t : Fin (M + 1), (Nat.choose (g t + c t.1) (g t) : ℝ)) *
          q ^ (∑ t : Fin (M + 1), S t.1 * g t))]
    have hcongr :
        (∑ w₂ ∈ boxLatticePaths ![M, N],
          (∏ t : Fin (M + 1),
            (Nat.choose ((ferrersSeq2D w₂).count t.1 + c t.1) ((ferrersSeq2D w₂).count t.1) : ℝ)) *
            q ^ (∑ t : Fin (M + 1), S t.1 * (ferrersSeq2D w₂).count t.1)) =
        ∑ w₂ ∈ boxLatticePaths ![M, N],
          (partitionDegeneracy hk m w₀ w₂ : ℝ) *
            q ^ seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
              (partMult M (ferrersSeq2D w₂)) := by
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      have hprod :
          (∏ t : Fin (M + 1),
            (Nat.choose ((ferrersSeq2D w₂).count t.1 + c t.1)
              ((ferrersSeq2D w₂).count t.1) : ℝ)) =
          (partitionDegeneracy hk m w₀ w₂ : ℝ) := by
        rw [Fin.prod_univ_eq_prod_range
          (fun r ↦ (Nat.choose ((ferrersSeq2D w₂).count r + c r) ((ferrersSeq2D w₂).count r) : ℝ))
          (M + 1), partitionDegeneracy_def, Nat.cast_prod]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        rw [getD_partMult (ferrersSeq2D w₂) hr_le]
      have hexp :
          (∑ t : Fin (M + 1), S t.1 * (ferrersSeq2D w₂).count t.1) =
            seqDot (restrictedPartSeq (prefixCounts hk m) w₀)
              (partMult M (ferrersSeq2D w₂)) := by
        have hlen₁ : (restrictedPartSeq (prefixCounts hk m) w₀).length = M + 1 := by
          rw [length_restrictedPartSeq (by omega : 1 ≤ k - 2), prefixCounts_apply]
          exact congrArg (fun idx ↦ m idx + 1) (Fin.ext (by dsimp; omega))
        rw [Fin.sum_univ_eq_sum_range (fun r ↦ S r * (ferrersSeq2D w₂).count r) (M + 1),
          seqDot_eq_sum_range_of_length hlen₁ (length_partMult M _)]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        rw [getD_partMult (ferrersSeq2D w₂) hr_le]
      rw [hprod, hexp]
    rw [hcongr]
    have hmaps : ∀ w₂ ∈ boxLatticePaths ![M, N],
        seqDot (restrictedPartSeq (prefixCounts hk m) w₀) (partMult M (ferrersSeq2D w₂)) ∈
          Finset.range ((∏ i : Fin (k - 1), m i) + 1) :=
      fun w₂ hw₂ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (seqDot_le_prod_of_mem_prefix_face hk hw₀ hw₂))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w₂ hw₂ ↦ by rw [(Finset.mem_filter.mp hw₂).2]
  change (1 / (Nat.multinomial Finset.univ m : ℝ)) * _ = _
  rw [hstep, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, ← kHopPMFFormula_eq_sum_partitionDegeneracy]

/-- **Combinatorial Probability Generating Function Identity**: for $k \ge 3$,
`m : Fin (k - 1) → ℕ`, and `q : ℝ`, the uniform average of $q^{\mathrm{pathVolume}(m, w)}$ over
`w ∈ boxLatticePaths m` equals `kHopPGFFormula hk m q`. -/
theorem uniform_boxLatticePaths_pgf_eq {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) (q : ℝ) :
    (1 / (Nat.multinomial Finset.univ m : ℝ)) *
        ∑ w ∈ boxLatticePaths m, q ^ pathVolume m w =
      kHopPGFFormula hk m q := by
  rw [kHopPGFFormula_eq_sum_kHopPMFFormula]
  have hmaps : ∀ w ∈ boxLatticePaths m,
      pathVolume m w ∈ Finset.range ((∏ i : Fin (k - 1), m i) + 1) :=
    fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (pathVolume_le_prod m w))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfib :
      (∑ w ∈ (boxLatticePaths m).filter (fun w ↦ pathVolume m w = n), q ^ pathVolume m w) =
        (((boxLatticePaths m).filter (fun w ↦ pathVolume m w = n)).card : ℝ) * q ^ n := by
    rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib, ← uniform_boxLatticePaths_pmf_eq]
  ring

/-- Normalization of `kHopPGFFormula` at $q = 1$: `kHopPGFFormula hk m 1 = 1`. -/
@[simp, grind =]
theorem kHopPGFFormula_one {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) :
    kHopPGFFormula hk m 1 = 1 := by
  rw [kHopPGFFormula_eq_sum_kHopPMFFormula]
  simp [sum_kHopPMFFormula_eq_one]

/-- Evaluation of `kHopPGFFormula` at $q = 0$ recovers the zero-path probability
`kHopPMFFormula hk m 0`. -/
theorem kHopPGFFormula_zero {k : ℕ} (hk : 3 ≤ k) (m : Fin (k - 1) → ℕ) :
    kHopPGFFormula hk m 0 = kHopPMFFormula hk m 0 := by
  rw [kHopPGFFormula_eq_sum_kHopPMFFormula, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn0
    rw [zero_pow hn0, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

/-! ### 3. Three-Hop Specializations ($k = 3$) and Four-Hop Worked Benchmark ($k = 4$) -/

private theorem eq_replicate_zero_fin_one :
    ∀ (w : List (Fin 1)), w = List.replicate (w.count 0) 0
  | [] => rfl
  | x :: w => by
    rcases Fin.eq_zero x with rfl
    rw [List.count_cons_self, List.replicate_succ, ← eq_replicate_zero_fin_one w]

private theorem boxLatticePaths_fin_one (c : Fin 1 → ℕ) :
    boxLatticePaths c = {List.replicate (c 0) 0} := by
  ext w
  rw [mem_boxLatticePaths, Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, fun hw i ↦ ?_⟩
  · rw [← hw 0]
    exact eq_replicate_zero_fin_one w
  · subst hw
    rcases Fin.eq_zero i with rfl
    exact List.count_replicate_self

private theorem multinomial_fin_one (m₁ : ℕ) :
    Nat.multinomial Finset.univ ![m₁] = 1 := by
  rw [← card_boxLatticePaths ![m₁], boxLatticePaths_fin_one, Finset.card_singleton]

private theorem multinomial_fin_two (m₁ m₂ : ℕ) :
    Nat.multinomial Finset.univ ![m₁, m₂] = Nat.choose (m₁ + m₂) m₁ :=
  (card_boxLatticePaths ![m₁, m₂]).symm.trans (card_boxLatticePaths_two m₁ m₂)

/-- **Three-Hop Probability Mass Function Formula** (restricted partition indicator sum): for
$k = 3$ and lens counts $m = (m_1, m_2)$, `kHopPMFFormula` simplifies to
$\binom{m_1 + m_2}{m_1}^{-1}$ times the number of $2$-dimensional paths in
`boxLatticePaths ![m₁, m₂]` with $(0, 1, \dots, m_1) \cdot \pi^\star(w) = n$. -/
theorem kHopPMFFormula_three_eq_sum_filter (m₁ m₂ n : ℕ) :
    kHopPMFFormula (le_rfl : 3 ≤ 3) ![m₁, m₂] n =
      (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) *
        ∑ w ∈ boxLatticePaths ![m₁, m₂] with
          seqDot (List.range (m₁ + 1)) (partMult m₁ (ferrersSeq2D w)) = n, (1 : ℝ) := by
  rw [kHopPMFFormula_def, multinomial_fin_two, boxLatticePaths_fin_one, Finset.sum_singleton]
  have hm_pair :
      ![(![m₁, m₂] : Fin 2 → ℕ) ⟨0, by omega⟩, (![m₁, m₂] : Fin 2 → ℕ) ⟨1, by omega⟩] =
        ![m₁, m₂] := by
    ext i
    fin_cases i <;> rfl
  have hm₀ : (![m₁, m₂] : Fin 2 → ℕ) ⟨0, by omega⟩ = m₁ := rfl
  have hseq :
      restrictedPartSeq (prefixCounts (le_rfl : 3 ≤ 3) ![m₁, m₂])
        (List.replicate (prefixCounts (le_rfl : 3 ≤ 3) ![m₁, m₂] 0) 0) =
      List.range (m₁ + 1) := by
    rw [restrictedPartSeq_one, prefixCounts_apply]
    rfl
  rw [hm_pair, hm₀, hseq]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ Finset.prod_eq_one fun r _ ↦ ?_
  rw [Finset.sum_eq_zero (fun x _ ↦ Fin.elim0 x), add_zero, Nat.choose_self, Nat.cast_one]

/-- **Three-Hop Probability Mass Function Formula** (enclosed area form): for $k = 3$ and
$m = (m_1, m_2)$, `kHopPMFFormula` equals the fraction of $2$-dimensional box lattice paths in
`boxLatticePaths ![m₁, m₂]` enclosing area `n`. -/
theorem kHopPMFFormula_three_eq_card_div (m₁ m₂ n : ℕ) :
    kHopPMFFormula (le_rfl : 3 ≤ 3) ![m₁, m₂] n =
      (((boxLatticePaths ![m₁, m₂]).filter fun w ↦ pathVolume ![m₁, m₂] w = n).card : ℝ) /
        (Nat.choose (m₁ + m₂) m₁ : ℝ) := by
  rw [← uniform_boxLatticePaths_pmf_eq (le_rfl : 3 ≤ 3) ![m₁, m₂] n, multinomial_fin_two]

/-- **Three-Hop Probability Generating Function Formula** (Cauchy product form): for $k = 3$ and
$m = (m_1, m_2)$, `kHopPGFFormula` simplifies to
$\binom{m_1 + m_2}{m_1}^{-1} [u^{m_2}] \prod_{t = 0}^{m_1} (1 - q^t u)^{-1}$. -/
theorem kHopPGFFormula_three_eq_coeffExtract (m₁ m₂ : ℕ) (q : ℝ) :
    kHopPGFFormula (le_rfl : 3 ≤ 3) ![m₁, m₂] q =
      (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) *
        coeffExtract ℝ m₂
          (∏ t ∈ Finset.range (m₁ + 1),
            (1 - PowerSeries.C (q ^ t) * PowerSeries.X : ℝ⟦X⟧)⁻¹) := by
  rw [kHopPGFFormula_def, multinomial_fin_two, boxLatticePaths_fin_one, Finset.sum_singleton]
  have hm₀ : (![m₁, m₂] : Fin 2 → ℕ) ⟨0, by omega⟩ = m₁ := rfl
  have hm₁ : (![m₁, m₂] : Fin 2 → ℕ) ⟨1, by omega⟩ = m₂ := rfl
  have hseq :
      restrictedPartSeq (prefixCounts (le_rfl : 3 ≤ 3) ![m₁, m₂])
        (List.replicate (prefixCounts (le_rfl : 3 ≤ 3) ![m₁, m₂] 0) 0) =
      List.range (m₁ + 1) := by
    rw [restrictedPartSeq_one, prefixCounts_apply]
    rfl
  rw [hm₀, hm₁, hseq]
  congr 2
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have ht_lt : t < (List.range (m₁ + 1)).length := by
    rw [List.length_range]
    exact Finset.mem_range.mp ht
  rw [List.getD_eq_getElem _ _ ht_lt, List.getElem_range,
    Finset.sum_eq_zero (fun x _ ↦ Fin.elim0 x), add_zero, pow_one]

/-- **Three-Hop Probability Generating Function Formula** (normalized Gaussian $q$-binomial form):
for $k = 3$ and $m = (m_1, m_2)$, `kHopPGFFormula` equals
$\binom{m_1 + m_2}{m_1}^{-1} \binom{m_1 + m_2}{m_1}_q$. -/
theorem kHopPGFFormula_three_eq_qBinom (m₁ m₂ : ℕ) (q : ℝ) :
    kHopPGFFormula (le_rfl : 3 ≤ 3) ![m₁, m₂] q =
      (1 / (Nat.choose (m₁ + m₂) m₁ : ℝ)) * QAnalogue.qBinom q (m₁ + m₂) m₁ := by
  rw [kHopPGFFormula_three_eq_coeffExtract, coeffExtract_prod_one_sub_q_pow_inv]

/-- Worked four-hop ($k = 4$) positivity check on $m = (4, 4, 4)$ at $n = 20$: using
`examplePath4`, `0 < kHopPMFFormula (Nat.le_succ 3) ![4, 4, 4] 20`. -/
theorem kHopPMFFormula_four_example_pos :
    0 < kHopPMFFormula (Nat.le_succ 3) ![4, 4, 4] 20 := by
  rw [← uniform_boxLatticePaths_pmf_eq]
  have hmem :
      examplePath4 ∈ (boxLatticePaths ![4, 4, 4]).filter fun w ↦ pathVolume ![4, 4, 4] w = 20 :=
    Finset.mem_filter.mpr ⟨examplePath4_mem_boxLatticePaths, pathVolume_examplePath4⟩
  have hcard : 0 < ((boxLatticePaths ![4, 4, 4]).filter
      fun w ↦ pathVolume ![4, 4, 4] w = 20).card :=
    Finset.card_pos.mpr ⟨examplePath4, hmem⟩
  have hden : 0 < Nat.multinomial Finset.univ (![4, 4, 4] : Fin 3 → ℕ) :=
    Nat.multinomial_pos Finset.univ _
  exact div_pos (Nat.cast_pos.mpr hcard) (Nat.cast_pos.mpr hden)

/-- Worked four-hop ($k = 4$) strict upper bound on $m = (4, 4, 4)$ at $n = 20$:
`kHopPMFFormula (Nat.le_succ 3) ![4, 4, 4] 20 < 1`. -/
theorem kHopPMFFormula_four_example_lt_one :
    kHopPMFFormula (Nat.le_succ 3) ![4, 4, 4] 20 < 1 := by
  rw [← uniform_boxLatticePaths_pmf_eq]
  let w₀ : List (Fin 3) := [2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0]
  have hw₀_mem : w₀ ∈ boxLatticePaths ![4, 4, 4] := by
    rw [mem_boxLatticePaths]
    intro i
    fin_cases i <;> rfl
  have hw₀_vol : pathVolume ![4, 4, 4] w₀ = 0 := by
    rw [pathVolume_eq_getD_restrictedPartSeq (by omega : 1 ≤ 3) hw₀_mem]
    decide
  have hw₀_not :
      w₀ ∉ (boxLatticePaths ![4, 4, 4]).filter fun w ↦ pathVolume ![4, 4, 4] w = 20 := by
    rw [Finset.mem_filter]
    rintro ⟨_, h20⟩
    rw [hw₀_vol] at h20
    omega
  have hssub :
      ((boxLatticePaths ![4, 4, 4]).filter fun w ↦ pathVolume ![4, 4, 4] w = 20) ⊂
        boxLatticePaths ![4, 4, 4] :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
      rw [← heq] at hw₀_mem
      exact hw₀_not hw₀_mem⟩
  have hlt :
      ((boxLatticePaths ![4, 4, 4]).filter fun w ↦ pathVolume ![4, 4, 4] w = 20).card <
        Nat.multinomial Finset.univ (![4, 4, 4] : Fin 3 → ℕ) :=
    (Finset.card_lt_card hssub).trans_eq (card_boxLatticePaths ![4, 4, 4])
  have hden : (0 : ℝ) < (Nat.multinomial Finset.univ (![4, 4, 4] : Fin 3 → ℕ) : ℝ) := by
    exact_mod_cast Nat.multinomial_pos Finset.univ _
  rw [div_lt_one hden]
  exact_mod_cast hlt

/-! ### 4. Boundary Discrepancy Analysis at $k = 2$ -/

/-- Lower bound $\ge 1$ on the real negative-binomial coefficient extraction
$[u^{m_1}] \prod_{t = 0}^{m_0} ((1 - q^{S_t} u)^{1 + c_t})^{-1}$ for any $q \ge 0$ whenever
$S_0 = 0$. -/
theorem one_le_coeffExtract_prod_negBinom_of_zero {q : ℝ} (hq : 0 ≤ q) (m₀ m₁ : ℕ)
    (S c : ℕ → ℕ) (hS0 : S 0 = 0) :
    1 ≤
      coeffExtract ℝ m₁
        (∏ t ∈ Finset.range (m₀ + 1),
          (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) := by
  rw [coeffExtract_prod_negBinom_field q m₀ m₁ S c]
  let f₀ : {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁} :=
    ⟨fun t ↦ if (t : ℕ) = 0 then m₁ else 0, by
      rw [Fin.sum_univ_succ]
      simp⟩
  let term : {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁} → ℝ := fun f ↦
    (∏ t : Fin (m₀ + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : ℝ)) *
      q ^ (∑ t : Fin (m₀ + 1), S t.1 * f.1 t)
  have hnonneg :
      ∀ f ∈ (Finset.univ : Finset {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁}),
        0 ≤ term f :=
    fun f _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (pow_nonneg hq _)
  have hf₀_val : term f₀ = (Nat.choose (m₁ + c 0) m₁ : ℝ) := by
    dsimp only [term]
    have hsum0 : ∑ t : Fin (m₀ + 1), S t.1 * f₀.1 t = 0 := by
      rw [Fin.sum_univ_succ]
      simp [f₀, hS0]
    have hprod0 :
        ∏ t : Fin (m₀ + 1), (Nat.choose (f₀.1 t + c t.1) (f₀.1 t) : ℝ) =
          (Nat.choose (m₁ + c 0) m₁ : ℝ) := by
      rw [Fin.prod_univ_succ]
      simp [f₀]
    rw [hsum0, hprod0, pow_zero, mul_one]
  have hpos : (1 : ℝ) ≤ (Nat.choose (m₁ + c 0) m₁ : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right m₁ (c 0))
  exact hpos.trans (hf₀_val ▸ Finset.single_le_sum hnonneg (Finset.mem_univ f₀))

/-- For any $m_1 \ge 1$, $q \in (0, 1)$, $m_0 \in \mathbb{N}$, and $S, c : \mathbb{N} \to
\mathbb{N}$ with $S_0 = 0$, the extracted real coefficient strictly exceeds $q^{m_1}$. -/
theorem lt_coeffExtract_prod_negBinom_of_mem_Ioo {m₁ : ℕ} (hm₁ : 1 ≤ m₁) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m₀ : ℕ) (S c : ℕ → ℕ) (hS0 : S 0 = 0) :
    q ^ m₁ <
      coeffExtract ℝ m₁
        (∏ t ∈ Finset.range (m₀ + 1),
          (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) := by
  have hlt1 : q ^ m₁ < 1 := pow_lt_one₀ hq.1.le hq.2 (by omega)
  exact hlt1.trans_le (one_le_coeffExtract_prod_negBinom_of_zero hq.1.le m₀ m₁ S c hS0)

/-- Constant-term ($q^0$) discrepancy over $\mathbb{R}[X]$: for any $D > 0$, $m_0 \in \mathbb{N}$,
$m_1 \ge 1$, $c : \mathbb{N} \to \mathbb{N}$, and $S : \mathbb{N} \to \mathbb{N}$ with $S_0 = 0$,
the normalized $q^0$ coefficient of $[u^{m_1}] \prod_{t = 0}^{m_0} (1 - q^{S_t} u)^{-(1 + c_t)}$ is
strictly positive, whereas $(q^{m_1}).\mathrm{coeff}\, 0 = 0$. -/
theorem pos_constantCoeff_two_hop_pgf_poly {D : ℝ} (hD : 0 < D) (m₀ : ℕ) {m₁ : ℕ}
    (hm₁ : 1 ≤ m₁) (S c : ℕ → ℕ) (hS0 : S 0 = 0) :
    0 < (1 / D) *
        ((coeffExtract ℝ[X] m₁
          (∏ t ∈ Finset.range (m₀ + 1),
            (((1 - PowerSeries.C (Polynomial.X ^ S t : ℝ[X]) * PowerSeries.X).invOfUnit 1) ^
              (1 + c t)))).coeff 0) ∧
      (Polynomial.X ^ m₁ : ℝ[X]).coeff 0 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [coeffExtract_prod_negBinom_poly ℝ m₀ m₁ S c, Polynomial.finsetSum_coeff]
    let f₀ : {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁} :=
      ⟨fun t ↦ if (t : ℕ) = 0 then m₁ else 0, by
        rw [Fin.sum_univ_succ]
        simp⟩
    let term : {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁} → ℝ := fun f ↦
      (Polynomial.C (∏ t : Fin (m₀ + 1), (Nat.choose (f.1 t + c t.1) (f.1 t) : ℝ)) *
        Polynomial.X ^ (∑ t : Fin (m₀ + 1), S t.1 * f.1 t)).coeff 0
    have hnonneg :
        ∀ f ∈ (Finset.univ : Finset {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁}),
          0 ≤ term f := by
      intro f _
      dsimp only [term]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · rw [mul_one]
        exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      · simp
    have hf₀_val : term f₀ = (Nat.choose (m₁ + c 0) m₁ : ℝ) := by
      dsimp only [term]
      have hsum0 : ∑ t : Fin (m₀ + 1), S t.1 * f₀.1 t = 0 := by
        rw [Fin.sum_univ_succ]
        simp [f₀, hS0]
      have hprod0 :
          ∏ t : Fin (m₀ + 1), (Nat.choose (f₀.1 t + c t.1) (f₀.1 t) : ℝ) =
            (Nat.choose (m₁ + c 0) m₁ : ℝ) := by
        rw [Fin.prod_univ_succ]
        simp [f₀]
      rw [hsum0, hprod0, pow_zero, mul_one, Polynomial.coeff_C_zero]
    have hpos : (1 : ℝ) ≤ (Nat.choose (m₁ + c 0) m₁ : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right m₁ (c 0))
    have hle1 : 1 ≤ ∑ f : {f : Fin (m₀ + 1) → ℕ // ∑ t : Fin (m₀ + 1), f t = m₁}, term f :=
      hpos.trans (hf₀_val ▸ Finset.single_le_sum hnonneg (Finset.mem_univ f₀))
    exact mul_pos (one_div_pos.mpr hD) (lt_of_lt_of_le zero_lt_one hle1)
  · rw [Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ m₁)]

/-- **Two-Hop Generating Function Boundary Discrepancy**: for any $m_1 \ge 1$,
$q \in (0, 1)$, $m_0 \in \mathbb{N}$, $S, c : \mathbb{N} \to \mathbb{N}$ with $S_0 = 0$, and any
positive normalization $D > 0$:
1. $q^{m_1} < 1 \le [u^{m_1}] \prod_{t = 0}^{m_0} ((1 - q^{S_t} u)^{1 + c_t})^{-1}$, so dividing
   by $\binom{m_1}{m_1} = 1$ strictly exceeds (and hence never equals) $q^{m_1}$;
2. the $q^0$ constant coefficient of $(1 / D) [u^{m_1}] \prod_{t = 0}^{m_0}
   (1 - q^{S_t} u)^{-(1 + c_t)} \in \mathbb{R}[X]$ is strictly positive, whereas the $q^0$
   coefficient of $q^{m_1}$ is $0$. -/
theorem two_hop_pgf_formula_discrepancy {m₁ : ℕ} (hm₁ : 1 ≤ m₁) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m₀ : ℕ) (S c : ℕ → ℕ) (hS0 : S 0 = 0) {D : ℝ} (hD : 0 < D) :
    q ^ m₁ < 1 ∧
      1 ≤ coeffExtract ℝ m₁
        (∏ t ∈ Finset.range (m₀ + 1),
          (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) ∧
      q ^ m₁ <
        coeffExtract ℝ m₁
          (∏ t ∈ Finset.range (m₀ + 1),
            (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) ∧
      q ^ m₁ <
        (1 / (Nat.multinomial Finset.univ ![m₁] : ℝ)) *
          coeffExtract ℝ m₁
            (∏ t ∈ Finset.range (m₀ + 1),
              (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) ∧
      0 < (1 / D) *
        ((coeffExtract ℝ[X] m₁
          (∏ t ∈ Finset.range (m₀ + 1),
            (((1 - PowerSeries.C (Polynomial.X ^ S t : ℝ[X]) * PowerSeries.X).invOfUnit 1) ^
              (1 + c t)))).coeff 0) ∧
      (Polynomial.X ^ m₁ : ℝ[X]).coeff 0 = 0 := by
  have hlt1 : q ^ m₁ < 1 := pow_lt_one₀ hq.1.le hq.2 (by omega)
  have hge1 := one_le_coeffExtract_prod_negBinom_of_zero hq.1.le m₀ m₁ S c hS0
  have hlt := lt_coeffExtract_prod_negBinom_of_mem_Ioo hm₁ hq m₀ S c hS0
  have hmult :
      (1 / (Nat.multinomial Finset.univ ![m₁] : ℝ)) *
        coeffExtract ℝ m₁
          (∏ t ∈ Finset.range (m₀ + 1),
            (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) =
      coeffExtract ℝ m₁
        (∏ t ∈ Finset.range (m₀ + 1),
          (((1 - PowerSeries.C (q ^ S t) * PowerSeries.X : ℝ⟦X⟧) ^ (1 + c t))⁻¹)) := by
    rw [multinomial_fin_one, Nat.cast_one, div_one, one_mul]
  obtain ⟨hpos0, hzero0⟩ := pos_constantCoeff_two_hop_pgf_poly hD m₀ hm₁ S c hS0
  exact ⟨hlt1, hge1, hlt, hmult.symm ▸ hlt, hpos0, hzero0⟩

end Papers.arxiv_2105_07731
