module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Chelpanov, "Alternative proof of
   upper bound of spanning trees in a graph", arXiv:2103.00310 (v3),
   https://arxiv.org/abs/2103.00310. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.Degree
public import Papers.arxiv_2103_00310.MultigraphLaplacian

import PaperLib.Analysis.Convex.Karamata
import PaperLib.Analysis.Matrix.SchurMajorization
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spanning-Tree Degree Upper Bound for Loopless Multigraphs

This module formalizes the augmented spectral majorization and spanning-tree degree bound from
Section 4.1 ("Generalization for multigraphs") of K. V. Chelpanov, *Alternative proof of upper
bound for spanning trees in a graph* (`arXiv:2103.00310v3`), on the canonical multigraph carrier
`Graph α β` under standard Lean axioms.

Building on the multigraph Laplacian, Kirchhoff product formula, and complement spectrum in
`MultigraphLaplacian`, Schur's diagonal majorization on `multigraphCompl G` establishes
`TauCeti.MajorizedBy (multigraphAugDegree G) (multigraphAugSpectrum G)`, i.e.
`(Δ + d_{n - 1}, …, Δ + d₀) ≺ (n * Δ, μ_{n - 1}, …, μ₁)`. Applying Karamata's multiplicative
inequality then yields `τ(G) ≤ (∏_{v ∈ V(G)} (Δ + d_v)) / (Δ * |V(G)|^2)` whenever `0 < Δ`.

## Main declarations

- `Papers.«arxiv-2103.00310».multigraphAugSpectrum`,
  `Papers.«arxiv-2103.00310».multigraphAugSpectrum_def`,
  `Papers.«arxiv-2103.00310».antitone_multigraphAugSpectrum`,
  `Papers.«arxiv-2103.00310».multigraphAugSpectrum_nonneg`,
  `Papers.«arxiv-2103.00310».sum_multigraphAugSpectrum`,
  `Papers.«arxiv-2103.00310».prod_multigraphAugSpectrum`: augmented descending spectrum
  `(n * Δ, μ_{n - 1}, …, μ₁)`.
- `Papers.«arxiv-2103.00310».multigraphAugDegree`,
  `Papers.«arxiv-2103.00310».multigraphAugDegree_def`,
  `Papers.«arxiv-2103.00310».antitone_multigraphAugDegree`,
  `Papers.«arxiv-2103.00310».sum_multigraphAugDegree`,
  `Papers.«arxiv-2103.00310».prod_multigraphAugDegree`: shifted descending degree tuple
  `(Δ + d_{n - 1}, …, Δ + d₀)`.
- `Papers.«arxiv-2103.00310».compl_degree_prefix_le_compl_eigenvalue_prefix`,
  `Papers.«arxiv-2103.00310».eigenvalue_prefix_le_augDegree_prefix`,
  `Papers.«arxiv-2103.00310».augDegree_prefix_le_augSpectrum_prefix`,
  `Papers.«arxiv-2103.00310».multigraphAugDegree_majorizedBy_multigraphAugSpectrum`: Schur
  complement prefix step and Chelpanov's multigraph majorization.
- `Papers.«arxiv-2103.00310».multigraph_spanningTreeCount_mul_le_prod`,
  `Papers.«arxiv-2103.00310».multigraph_spanningTreeCount_le`,
  `Papers.«arxiv-2103.00310».multigraph_spanningTreeCount_le_sortedDegree`: multigraph
  spanning-tree degree upper bound in cleared-denominator, coordinate-free, and sorted-degree forms.

## Source correspondence

`main.tex`, Section 4.1 (`\subsection{Generalization for
multigraphs}`, lines 192–213):
- Theorem 4.2 and proof (lines 192–213): `compl_degree_prefix_le_compl_eigenvalue_prefix`,
  `eigenvalue_prefix_le_augDegree_prefix`, `augDegree_prefix_le_augSpectrum_prefix`,
  `multigraphAugDegree_majorizedBy_multigraphAugSpectrum`,
  `multigraph_spanningTreeCount_mul_le_prod`, `multigraph_spanningTreeCount_le`,
  `multigraph_spanningTreeCount_le_sortedDegree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00310

open Finset Matrix Set
open scoped BigOperators Graph

/-! ### 1. Augmented Descending Spectrum and Shifted Degree Sequence -/

/-- Chelpanov's augmented descending spectrum `(n * Δ, μ_{n - 1}, …, μ₁)` of a finite multigraph
`G`, indexed by `Fin (Fintype.card V(G))`. -/
noncomputable def multigraphAugSpectrum {α β : Type*} (G : Graph α β)
    [Fintype V(G)] : Fin (Fintype.card V(G)) → ℝ :=
  fun i ↦
    if hi : i.1 = 0 then (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)
    else multigraphAscEigenvalue G ⟨Fintype.card V(G) - i.1, by have := i.isLt; omega⟩

/-- Definitional expansion of `multigraphAugSpectrum`. -/
theorem multigraphAugSpectrum_def {α β : Type*} (G : Graph α β)
    [Fintype V(G)] :
    multigraphAugSpectrum G = fun i ↦
      if hi : i.1 = 0 then (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)
      else multigraphAscEigenvalue G ⟨Fintype.card V(G) - i.1, by have := i.isLt; omega⟩ := by
  unfold multigraphAugSpectrum
  rfl

/-- Shifted descending degree sequence `(Δ + d_{n - 1}, …, Δ + d₀)` of a finite multigraph `G`. -/
noncomputable def multigraphAugDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    Fin (Fintype.card V(G)) → ℝ :=
  fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i.rev : ℝ)

/-- Definitional expansion of `multigraphAugDegree`. -/
theorem multigraphAugDegree_def {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    multigraphAugDegree G =
      fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i.rev : ℝ) := by
  unfold multigraphAugDegree
  rfl

/-- On a finite loopless multigraph, `multigraphAugSpectrum G` is antitone. -/
theorem antitone_multigraphAugSpectrum {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] : Antitone (multigraphAugSpectrum G) := by
  intro i j hij
  rw [multigraphAugSpectrum_def]
  by_cases hi : i.1 = 0
  · by_cases hj : j.1 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      exact (multigraphAscEigenvalue_mem_Icc G ⟨Fintype.card V(G) - j.1, by omega⟩).2
  · have hj : j.1 ≠ 0 := by omega
    simp only [hi, hj, ↓reduceDIte]
    exact multigraphAscEigenvalue_mono G (show Fintype.card V(G) - j.1 ≤ Fintype.card V(G) - i.1 by
      omega)

/-- The shifted descending degree sequence `multigraphAugDegree G` is antitone. -/
theorem antitone_multigraphAugDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    Antitone (multigraphAugDegree G) := by
  intro i j hij
  rw [multigraphAugDegree_def]
  have hle := multigraphSortedDegree_monotone G (Fin.rev_le_rev.mpr hij)
  dsimp only; gcongr

/-- Every entry of `multigraphAugSpectrum G` is nonnegative. -/
theorem multigraphAugSpectrum_nonneg {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (i : Fin (Fintype.card V(G))) :
    0 ≤ multigraphAugSpectrum G i := by
  rw [multigraphAugSpectrum_def]; dsimp only; split_ifs
  · positivity
  · exact multigraphAscEigenvalue_nonneg G _

private lemma sum_fin_eq_zero_add_tail {n : ℕ} {M : Type*} [AddCommMonoid M]
    [NeZero n] (f : Fin n → M) :
    ∑ i : Fin n, f i = f 0 + ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  have hn : 0 < n := NeZero.pos n
  rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hn)) f, Fin.sum_univ_succ]
  congr 1

private lemma prod_fin_eq_zero_mul_tail {n : ℕ} {M : Type*} [CommMonoid M]
    [NeZero n] (f : Fin n → M) :
    ∏ i : Fin n, f i = f 0 * ∏ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  have hn : 0 < n := NeZero.pos n
  rw [← Equiv.prod_comp (finCongr (Nat.sub_add_cancel hn)) f, Fin.prod_univ_succ]
  congr 1

/-- On a nonempty finite loopless multigraph, the sum of `multigraphAugSpectrum G` equals
`|V(G)| * Δ + ∑ v, G.degree v.1`. -/
theorem sum_multigraphAugSpectrum {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] [Nonempty V(G)] :
    ∑ i : Fin (Fintype.card V(G)), multigraphAugSpectrum G i =
      (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) +
        ∑ v : V(G), (G.degree v.1 : ℝ) := by
  let n := Fintype.card V(G)
  rw [sum_fin_eq_zero_add_tail (multigraphAugSpectrum G)]
  have h0 : multigraphAugSpectrum G 0 = (n : ℝ) * (G.maxMultiplicity : ℝ) := by
    rw [multigraphAugSpectrum_def]; simp [n]
  have htail : ∑ k : Fin (n - 1), multigraphAugSpectrum G ⟨k.1 + 1, by omega⟩ =
      ∑ k : Fin (n - 1), multigraphAscEigenvalue G ⟨k.1 + 1, by omega⟩ := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [multigraphAugSpectrum_def]
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte]
    congr 1; ext; dsimp; have := k.isLt; omega
  have hsum_eig : ∑ i : Fin n, multigraphAscEigenvalue G i =
      ∑ k : Fin (n - 1), multigraphAscEigenvalue G ⟨k.1 + 1, by omega⟩ := by
    rw [sum_fin_eq_zero_add_tail (multigraphAscEigenvalue G), multigraphAscEigenvalue_zero G,
      zero_add]
  rw [h0, htail, ← hsum_eig, sum_multigraphAscEigenvalue_eq_sum_degree G]

/-- The sum of `multigraphAugDegree G` equals `|V(G)| * Δ + ∑ v, G.degree v.1`. -/
theorem sum_multigraphAugDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    ∑ i : Fin (Fintype.card V(G)), multigraphAugDegree G i =
      (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) +
        ∑ v : V(G), (G.degree v.1 : ℝ) := by
  rw [multigraphAugDegree_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  obtain ⟨e, he⟩ := exists_equiv_multigraphSortedDegree G
  change ∑ i, (fun j ↦ (multigraphSortedDegree G j : ℝ)) (Fin.revPerm i) = _
  rw [Equiv.sum_comp Fin.revPerm (fun j ↦ (multigraphSortedDegree G j : ℝ))]
  simp_rw [← he]; exact Equiv.sum_comp e fun v : V(G) ↦ (G.degree v.1 : ℝ)

/-- On a nonempty finite multigraph, the product of `multigraphAugSpectrum G` equals
`Δ * |V(G)|^2 * G.spanningTreeCount`. -/
theorem prod_multigraphAugSpectrum {α β : Type*} (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] [Nonempty V(G)] :
    ∏ i : Fin (Fintype.card V(G)), multigraphAugSpectrum G i =
      (G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2 * (G.spanningTreeCount : ℝ) := by
  let n := Fintype.card V(G)
  rw [prod_fin_eq_zero_mul_tail (multigraphAugSpectrum G)]
  have h0 : multigraphAugSpectrum G 0 = (n : ℝ) * (G.maxMultiplicity : ℝ) := by
    rw [multigraphAugSpectrum_def]; simp [n]
  have htail : ∏ k : Fin (n - 1), multigraphAugSpectrum G ⟨k.1 + 1, by omega⟩ =
      ∏ k : Fin (n - 1), multigraphAscEigenvalue G ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [multigraphAugSpectrum_def]
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte]
    congr 1; ext; dsimp; have := k.isLt; omega
  rw [h0, htail, ← multigraph_spanningTreeCount_mul_card_eq_prod G]; ring

/-- The product of `multigraphAugDegree G` equals `∏ v : V(G), (Δ + G.degree v.1)`. -/
theorem prod_multigraphAugDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    ∏ i : Fin (Fintype.card V(G)), multigraphAugDegree G i =
      ∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ)) := by
  rw [multigraphAugDegree_def]
  change ∏ i, ((fun j ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G j : ℝ))
    (Fin.revPerm i)) = _
  rw [Equiv.prod_comp Fin.revPerm
      (fun j ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G j : ℝ)),
    prod_add_multigraphSortedDegree]

/-! ### 2. Complement Schur Majorization and Spanning-Tree Upper Bound (`main.tex` L192–213) -/

/-- Complement Schur prefix inequality: for every `m ≤ |V(G)| - 1`, the sum of the `m` largest
complement vertex degrees `((|V(G)| - 1) * Δ - d_j)` is at most the sum of the `m` largest
complement Laplacian eigenvalues `(|V(G)| * Δ - μ_{j + 1})`. -/
theorem compl_degree_prefix_le_compl_eigenvalue_prefix {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] {m : ℕ} (hm : m ≤ Fintype.card V(G) - 1) :
    ∑ j : Fin m,
        (((Fintype.card V(G) - 1 : ℕ) : ℝ) * (G.maxMultiplicity : ℝ) -
          (multigraphSortedDegree G ⟨j.1, by omega⟩ : ℝ)) ≤
      ∑ j : Fin m,
        ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) -
          multigraphAscEigenvalue G ⟨j.1 + 1, by omega⟩) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  let _ := Classical.decEq V(G)
  have hne : Nonempty V(G) := Fintype.card_pos_iff.mp (by omega)
  let hHc := isHermitian_multigraphLapMatrix (multigraphCompl G)
  let e : Fin (Fintype.card V(G)) ≃ V(G) := (Fintype.equivFin V(G)).symm
  have hschur := hHc.sum_decSort_re_diag_prefix_le_sum_eigenvalues₀ e m
  have hdiag : (fun i : Fin (Fintype.card V(G)) ↦
      RCLike.re (multigraphLapMatrix (multigraphCompl G) (e i) (e i))) =
      (fun d : ℕ ↦ ((Fintype.card V(G) - 1 : ℕ) : ℝ) * (G.maxMultiplicity : ℝ) - (d : ℝ)) ∘
        (fun i ↦ G.degree (e i).1) := by
    ext i
    have hdiag_val := multigraphLapMatrix_apply_self (multigraphCompl G) (e i)
    have hdeg := degree_multigraphCompl G (e i)
    have hle := degree_le_card_sub_one_mul_maxMultiplicity G (e i)
    simp only [Function.comp_apply, RCLike.re_to_real]
    rw [hdiag_val, hdeg, Nat.cast_sub hle, Nat.cast_mul]
  have hanti : Antitone
      (fun d : ℕ ↦ ((Fintype.card V(G) - 1 : ℕ) : ℝ) * (G.maxMultiplicity : ℝ) - (d : ℝ)) :=
    fun _ _ hab ↦ sub_le_sub_left (Nat.cast_le.mpr hab) _
  rw [hdiag, TauCeti.decSort_comp_antitone hanti, show (fun i ↦ G.degree (e i).1) =
    (fun i ↦ G.degree ((Fintype.equivFin V(G)).symm i).1) from rfl,
    ← multigraphSortedDegree_def] at hschur
  dsimp only [Function.comp_def] at hschur
  have hm_le : m ≤ Fintype.card V(G) := by omega
  have hlhs : TauCeti.prefixSum m
      (fun i : Fin (Fintype.card V(G)) ↦
        ((Fintype.card V(G) - 1 : ℕ) : ℝ) * (G.maxMultiplicity : ℝ) -
          (multigraphSortedDegree G i : ℝ)) =
      ∑ j : Fin m, (((Fintype.card V(G) - 1 : ℕ) : ℝ) * (G.maxMultiplicity : ℝ) -
        (multigraphSortedDegree G ⟨j.1, by omega⟩ : ℝ)) := by
    rw [TauCeti.prefixSum_eq_sum_castLE hm_le]; rfl
  have hrhs : TauCeti.prefixSum m hHc.eigenvalues₀ =
      ∑ j : Fin m, ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) -
        multigraphAscEigenvalue G ⟨j.1 + 1, by omega⟩) := by
    rw [TauCeti.prefixSum_eq_sum_castLE hm_le]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let k : Fin (Fintype.card V(G) - 1) := ⟨Fintype.card V(G) - 2 - j.1, by omega⟩
    have hrev : (Fin.castLE hm_le j).rev = ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
      ext; simp only [Fin.val_rev, Fin.val_castLE, k]; omega
    have heig : hHc.eigenvalues₀ (Fin.castLE hm_le j) =
        multigraphAscEigenvalue (multigraphCompl G) (Fin.castLE hm_le j).rev := by
      rw [multigraphAscEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
    rw [heig, hrev, multigraphAscEigenvalue_compl G k]
    congr 2; ext; simp only [k]; omega
  rwa [hlhs, hrhs] at hschur

/-- Ascending spectral prefix bound: for every `m ≤ |V(G)| - 1`, `μ₁ + ⋯ + μ_m ≤
(Δ + d₀) + ⋯ + (Δ + d_{m - 1})`. -/
theorem eigenvalue_prefix_le_augDegree_prefix {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] {m : ℕ} (hm : m ≤ Fintype.card V(G) - 1) :
    ∑ j : Fin m, multigraphAscEigenvalue G ⟨j.1 + 1, by omega⟩ ≤
      ∑ j : Fin m, ((G.maxMultiplicity : ℝ) + (multigraphSortedDegree G ⟨j.1, by omega⟩ : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have h1 : 1 ≤ Fintype.card V(G) := by omega
  have h := compl_degree_prefix_le_compl_eigenvalue_prefix G hm
  have hterm : ∀ j : Fin m,
      ((Fintype.card V(G) - 1 : ℕ) : ℝ) * (G.maxMultiplicity : ℝ) -
        (multigraphSortedDegree G ⟨j.1, by omega⟩ : ℝ) =
      (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) -
        ((G.maxMultiplicity : ℝ) + (multigraphSortedDegree G ⟨j.1, by omega⟩ : ℝ)) := fun j ↦ by
    rw [Nat.cast_sub h1, Nat.cast_one]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  linarith

private lemma incSort_multigraphAugSpectrum {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] :
    TauCeti.incSort (multigraphAugSpectrum G) = multigraphAugSpectrum G ∘ Fin.rev := by
  have hmono : Monotone (multigraphAugSpectrum G ∘ Fin.rev) := fun _ _ hij ↦
    antitone_multigraphAugSpectrum G (Fin.rev_le_rev.mpr hij)
  calc
    TauCeti.incSort (multigraphAugSpectrum G)
        = TauCeti.incSort ((multigraphAugSpectrum G ∘ Fin.rev) ∘ Fin.revPerm) := by
          congr 1; ext i; simp
    _ = TauCeti.incSort (multigraphAugSpectrum G ∘ Fin.rev) :=
          TauCeti.incSort_comp_perm _ Fin.revPerm
    _ = multigraphAugSpectrum G ∘ Fin.rev := TauCeti.incSort_eq_self_of_monotone hmono

private lemma incSort_multigraphAugDegree {α β : Type*} (G : Graph α β) [Fintype V(G)] :
    TauCeti.incSort (multigraphAugDegree G) =
      fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i : ℝ) := by
  have hmono : Monotone (fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i : ℝ)) :=
    fun _ _ hij ↦ by have := multigraphSortedDegree_monotone G hij; dsimp only; gcongr
  calc
    TauCeti.incSort (multigraphAugDegree G)
        = TauCeti.incSort
            ((fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i : ℝ)) ∘
              Fin.revPerm) := by
          rw [multigraphAugDegree_def]; rfl
    _ = TauCeti.incSort (fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i : ℝ)) :=
          TauCeti.incSort_comp_perm _ Fin.revPerm
    _ = fun i ↦ (G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i : ℝ) :=
          TauCeti.incSort_eq_self_of_monotone hmono

/-- Descending augmented prefix bound: for every `k : ℕ`, the `k`-prefix sum of
`multigraphAugDegree G` is at most the `k`-prefix sum of `multigraphAugSpectrum G`. -/
theorem augDegree_prefix_le_augSpectrum_prefix {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (k : ℕ) :
    TauCeti.prefixSum k (multigraphAugDegree G) ≤
      TauCeti.prefixSum k (multigraphAugSpectrum G) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [TauCeti.prefixSum_zero, TauCeti.prefixSum_zero]
  by_cases hk_le : Fintype.card V(G) ≤ k
  · by_cases hne : Nonempty V(G)
    · rw [TauCeti.prefixSum_of_le hk_le, TauCeti.prefixSum_of_le hk_le,
        sum_multigraphAugDegree G, sum_multigraphAugSpectrum G]
    · have hempty : IsEmpty V(G) := not_nonempty_iff.mp hne
      have hfin0 : IsEmpty (Fin (Fintype.card V(G))) := by
        rw [Fintype.card_eq_zero]; exact Fin.isEmpty'
      rw [TauCeti.prefixSum_of_le hk_le, TauCeti.prefixSum_of_le hk_le,
        Fintype.sum_empty, Fintype.sum_empty]
  · have hk : k ≤ Fintype.card V(G) := by omega
    have hne : Nonempty V(G) := Fintype.card_pos_iff.mp (by omega)
    have hbot := eigenvalue_prefix_le_augDegree_prefix G (show Fintype.card V(G) - k ≤
      Fintype.card V(G) - 1 by omega)
    have hsplit_x := TauCeti.prefixSum_decSort_add_prefixSum_incSort hk (multigraphAugDegree G)
    have hsplit_y := TauCeti.prefixSum_decSort_add_prefixSum_incSort hk (multigraphAugSpectrum G)
    rw [TauCeti.decSort_eq_self_of_antitone (antitone_multigraphAugDegree G),
      incSort_multigraphAugDegree G] at hsplit_x
    rw [TauCeti.decSort_eq_self_of_antitone (antitone_multigraphAugSpectrum G),
      incSort_multigraphAugSpectrum G] at hsplit_y
    have hmk : Fintype.card V(G) - k ≤ Fintype.card V(G) := Nat.sub_le _ _
    rw [TauCeti.prefixSum_eq_sum_castLE hmk] at hsplit_x hsplit_y
    have hy_bot :
        ∑ j : Fin (Fintype.card V(G) - k),
            (multigraphAugSpectrum G ∘ Fin.rev) (Fin.castLE hmk j) =
          ∑ j : Fin (Fintype.card V(G) - k), multigraphAscEigenvalue G ⟨j.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrev_ne : (Fin.castLE hmk j).rev.1 ≠ 0 := by
        simp only [Fin.val_rev, Fin.val_castLE]; omega
      rw [Function.comp_apply, multigraphAugSpectrum_def]
      simp only [hrev_ne, ↓reduceDIte]
      congr 1; ext; simp only [Fin.val_rev, Fin.val_castLE]; omega
    rw [hy_bot] at hsplit_y
    have htot : ∑ i, multigraphAugDegree G i = ∑ i, multigraphAugSpectrum G i := by
      rw [sum_multigraphAugDegree G, sum_multigraphAugSpectrum G]
    change _ + ∑ j : Fin (Fintype.card V(G) - k),
      ((G.maxMultiplicity : ℝ) + (multigraphSortedDegree G ⟨j.1, by omega⟩ : ℝ)) = _ at hsplit_x
    linarith

/-- Chelpanov's multigraph majorization: `multigraphAugDegree G = (Δ + d_{n - 1}, …, Δ + d₀)` is
majorized by `multigraphAugSpectrum G = (n * Δ, μ_{n - 1}, …, μ₁)`. -/
theorem multigraphAugDegree_majorizedBy_multigraphAugSpectrum {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] :
    TauCeti.MajorizedBy (multigraphAugDegree G) (multigraphAugSpectrum G) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_iff.mpr fun k ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_self_of_antitone (antitone_multigraphAugDegree G),
      TauCeti.decSort_eq_self_of_antitone (antitone_multigraphAugSpectrum G)]
    exact augDegree_prefix_le_augSpectrum_prefix G k
  · by_cases hne : Nonempty V(G)
    · rw [sum_multigraphAugDegree G, sum_multigraphAugSpectrum G]
    · have hempty : IsEmpty V(G) := not_nonempty_iff.mp hne
      have hfin0 : IsEmpty (Fin (Fintype.card V(G))) := by
        rw [Fintype.card_eq_zero]; exact Fin.isEmpty'
      rw [Fintype.sum_empty, Fintype.sum_empty]

/-- Cleared-denominator multigraph spanning-tree bound: for any finite loopless multigraph `G`,
`Δ * |V(G)|^2 * τ(G) ≤ ∏_{v ∈ V(G)} (Δ + d_v)`. -/
theorem multigraph_spanningTreeCount_mul_le_prod {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] :
    (G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2 * (G.spanningTreeCount : ℝ) ≤
      ∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ)) := by
  by_cases hne : Nonempty V(G)
  · rw [← prod_multigraphAugSpectrum G, ← prod_multigraphAugDegree G]
    exact Convex.prod_le_prod_of_majorizedBy_nonneg
      (multigraphAugDegree_majorizedBy_multigraphAugSpectrum G)
      (multigraphAugSpectrum_nonneg G)
  · rw [not_nonempty_iff] at hne; simp [Fintype.card_eq_zero]

/-- Multigraph spanning-tree upper bound (coordinate-free product form): on a finite loopless
multigraph `G` with `0 < G.maxMultiplicity`, the spanning-tree count `τ(G)` is at most
`(∏_{v ∈ V(G)} (Δ + d_v)) / (Δ * |V(G)|^2)`. -/
theorem multigraph_spanningTreeCount_le {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (hΔ : 0 < G.maxMultiplicity) :
    (G.spanningTreeCount : ℝ) ≤
      (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
        ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) := by
  have hn2 := two_le_card_of_maxMultiplicity_pos G hΔ
  have hden : 0 < (G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2 := by
    have : (0 : ℝ) < G.maxMultiplicity := Nat.cast_pos.mpr hΔ
    have : (0 : ℝ) < Fintype.card V(G) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [le_div_iff₀ hden, mul_comm]; exact multigraph_spanningTreeCount_mul_le_prod G

/-- Multigraph spanning-tree upper bound in terms of the sorted ascending degree sequence
`d₀ ≤ d₁ ≤ ⋯ ≤ d_{n - 1}` (`multigraphSortedDegree G`). -/
theorem multigraph_spanningTreeCount_le_sortedDegree {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (hΔ : 0 < G.maxMultiplicity) :
    (G.spanningTreeCount : ℝ) ≤
      (∏ i : Fin (Fintype.card V(G)),
        ((G.maxMultiplicity : ℝ) + (multigraphSortedDegree G i : ℝ))) /
        ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) := by
  rw [prod_add_multigraphSortedDegree]; exact multigraph_spanningTreeCount_le G hΔ

end Papers.arxiv_2103_00310
