module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Dispersion Problems in a Metric Space", arXiv:2105.09313v2,
   https://arxiv.org/abs/2105.09313v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.TSP.Approximation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2105_09313.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.List.MergeSort
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Encoded Finite Metric Instances for the $c$-Dispersion Problem

This module defines encoded finite metric instances `MetricDispersionInstance` (represented as an
integer distance matrix `dist : List (List ℕ)` together with target size `k` and threshold `bound`,
reusing `Cslib.Complexity.TSP.dist` and `Cslib.Complexity.TSP.IsMetric` from `CslibFrontier`),
builds the genuine Mathlib `MetricSpace` carrier `MetricMatrixPoint` on any `IsMetricMatrix`,
defines the executable dispersion cost `matrixPointCost` and `matrixDispersionCost`, and proves
both exact equivalence with `Defs.dispersionCost` and `MultiTapeTM` polynomial-time computability.

## Main definitions

- `Papers.arxiv_2105_09313.MetricDispersionInstance`: encoded instance `(dist, k, bound)` with
  canonical binary encoding `encMetricDispersion`.
- `Papers.arxiv_2105_09313.IsMetricMatrix`: genuine finite metric matrix extending
  `Cslib.Complexity.TSP.IsMetric` with zero diagonal and strictly positive off-diagonal distances.
- `Papers.arxiv_2105_09313.MetricMatrixPoint`: finite metric space carrier on `Fin D.length`
  endowed with a genuine `MetricSpace` instance.
- `Papers.arxiv_2105_09313.matrixPointCost` and
  `Papers.arxiv_2105_09313.matrixDispersionCost`: executable list-based $c$-dispersion costs.

## Main results

- `Papers.arxiv_2105_09313.matrixPointCost_cast_eq` and
  `Papers.arxiv_2105_09313.matrixDispersionCost_cast_eq`: exact identity between the executable
  matrix dispersion cost and `Defs.dispersionCost` on `MetricMatrixPoint D hD`.
-/

public section

namespace Papers.arxiv_2105_09313

open Turing.MultiTapeTM ComputableInPolyTime

/-- An encoded finite-metric instance of the $c$-dispersion problem: a distance matrix
`dist : List (List ℕ)` on points `{0, …, dist.length - 1}`, a target cardinality `k`, and a
dispersion threshold `bound`. -/
@[ext]
structure MetricDispersionInstance where
  /-- Distance matrix `dist[i][j] = d(i, j)` in binary. -/
  dist : List (List ℕ)
  /-- Target subset cardinality `k`. -/
  k : ℕ
  /-- Target dispersion bound `B` (set to `2c` in Section 4, `main.tex`:L206). -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encMetricDispersion`. -/
def encMetricDispersionTuple : (List (List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encList (encList encNat)) encNat) encNat

/-- Binary encoding of `MetricDispersionInstance` via framed pairs of `encList (encList encNat)`
and binary `encNat`. -/
def encMetricDispersion : MetricDispersionInstance ↪ List Bool :=
  ⟨fun x ↦ encMetricDispersionTuple ((x.dist, x.k), x.bound), fun x y h ↦ by
    have h' := encMetricDispersionTuple.injective h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    exact MetricDispersionInstance.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1) h2⟩

private theorem encMetricDispersion_apply (x : MetricDispersionInstance) :
    encMetricDispersion x = encMetricDispersionTuple ((x.dist, x.k), x.bound) := rfl

/-- Projection `dist` of `MetricDispersionInstance` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_metricDispersion_dist {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MetricDispersionInstance}
    (hf : ComputableInPolyTime f enc encMetricDispersion) :
    ComputableInPolyTime (fun a ↦ (f a).dist) enc (encList (encList encNat)) := by
  have h1 : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ ((x.dist, x.k), x.bound))
      encMetricDispersion encMetricDispersionTuple :=
    ComputableInPolyTime.of_eq fun x ↦ (encMetricDispersion_apply x).symm
  have h2 : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ x.dist)
      encMetricDispersion (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
  exact h2.comp hf

/-- Projection `k` of `MetricDispersionInstance` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_metricDispersion_k {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MetricDispersionInstance}
    (hf : ComputableInPolyTime f enc encMetricDispersion) :
    ComputableInPolyTime (fun a ↦ (f a).k) enc encNat := by
  have h1 : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ ((x.dist, x.k), x.bound))
      encMetricDispersion encMetricDispersionTuple :=
    ComputableInPolyTime.of_eq fun x ↦ (encMetricDispersion_apply x).symm
  have h2 : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ x.k)
      encMetricDispersion encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
  exact h2.comp hf

/-- Projection `bound` of `MetricDispersionInstance` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_metricDispersion_bound {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MetricDispersionInstance}
    (hf : ComputableInPolyTime f enc encMetricDispersion) :
    ComputableInPolyTime (fun a ↦ (f a).bound) enc encNat := by
  have h1 : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ ((x.dist, x.k), x.bound))
      encMetricDispersion encMetricDispersionTuple :=
    ComputableInPolyTime.of_eq fun x ↦ (encMetricDispersion_apply x).symm
  have h2 : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ x.bound)
      encMetricDispersion encNat :=
    (ComputableInPolyTime.snd _ _).comp h1
  exact h2.comp hf

/-- Constructor `MetricDispersionInstance.mk` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_metricDispersion_mk {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → List (List ℕ)} {k b : γ → ℕ}
    (hd : ComputableInPolyTime d enc (encList (encList encNat)))
    (hk : ComputableInPolyTime k enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun a ↦ (⟨d a, k a, b a⟩ : MetricDispersionInstance))
      enc encMetricDispersion :=
  ((hd.prod hk).prod hb).of_enc_eq fun a ↦ encMetricDispersion_apply ⟨d a, k a, b a⟩

/-- A distance matrix `D : List (List ℕ)` defines a genuine finite metric space on
`{0, …, D.length - 1}` when it satisfies `Cslib.Complexity.TSP.IsMetric D` (symmetry and triangle
inequality) together with zero diagonal and strictly positive off-diagonal distances. -/
structure IsMetricMatrix (D : List (List ℕ)) : Prop extends Cslib.Complexity.TSP.IsMetric D where
  /-- Zero distance on the diagonal. -/
  diag_zero : ∀ i < D.length, Cslib.Complexity.TSP.dist D i i = 0
  /-- Strictly positive distance between distinct points. -/
  pos_of_ne : ∀ i < D.length, ∀ j < D.length, i ≠ j → 0 < Cslib.Complexity.TSP.dist D i j

/-- Point carrier of the finite metric space induced by an `IsMetricMatrix` `D`. -/
@[ext]
structure MetricMatrixPoint (D : List (List ℕ)) (hD : IsMetricMatrix D) where
  /-- Index of the point in `Fin D.length`. -/
  idx : Fin D.length

instance instDecidableEqMetricMatrixPoint (D : List (List ℕ)) (hD : IsMetricMatrix D) :
    DecidableEq (MetricMatrixPoint D hD) := fun x y ↦
  decidable_of_iff (x.idx = y.idx) ⟨MetricMatrixPoint.ext, congrArg MetricMatrixPoint.idx⟩

/-- Canonical `Fintype` instance on `MetricMatrixPoint D hD` induced by `Fin D.length`. -/
instance instFintypeMetricMatrixPoint (D : List (List ℕ)) (hD : IsMetricMatrix D) :
    Fintype (MetricMatrixPoint D hD) where
  elems := (Finset.univ : Finset (Fin D.length)).map
    ⟨MetricMatrixPoint.mk, fun _ _ h ↦ congrArg MetricMatrixPoint.idx h⟩
  complete x := Finset.mem_map.mpr ⟨x.idx, Finset.mem_univ _, rfl⟩

/-- Cardinality of `Finset.univ : Finset (MetricMatrixPoint D hD)` equals `D.length`. -/
theorem card_univ_metricMatrixPoint (D : List (List ℕ)) (hD : IsMetricMatrix D) :
    (Finset.univ : Finset (MetricMatrixPoint D hD)).card = D.length := by
  change ((Finset.univ : Finset (Fin D.length)).map
    ⟨MetricMatrixPoint.mk, fun _ _ h ↦ congrArg MetricMatrixPoint.idx h⟩).card = D.length
  rw [Finset.card_map, Finset.card_fin]

/-- Genuine Mathlib `MetricSpace` structure on `MetricMatrixPoint D hD` with
`dist x y = (Cslib.Complexity.TSP.dist D x.idx y.idx : ℝ)`. -/
instance instMetricSpaceMetricMatrixPoint (D : List (List ℕ)) (hD : IsMetricMatrix D) :
    MetricSpace (MetricMatrixPoint D hD) where
  dist x y := (Cslib.Complexity.TSP.dist D x.idx y.idx : ℝ)
  dist_self x := by simp [hD.diag_zero x.idx x.idx.isLt]
  dist_comm x y := by exact_mod_cast hD.symm x.idx x.idx.isLt y.idx y.idx.isLt
  dist_triangle x y z := by
    exact_mod_cast hD.triangle x.idx x.idx.isLt y.idx y.idx.isLt z.idx z.idx.isLt
  eq_of_dist_eq_zero {x y} hxy := by
    have h0 : Cslib.Complexity.TSP.dist D x.idx y.idx = 0 := by exact_mod_cast hxy
    by_contra hne
    have hne' : (x.idx : ℕ) ≠ (y.idx : ℕ) := fun h ↦ hne (MetricMatrixPoint.ext (Fin.ext h))
    have hpos := hD.pos_of_ne x.idx x.idx.isLt y.idx y.idx.isLt hne'
    omega

/-- Distance formula on `MetricMatrixPoint D hD`. -/
theorem metricMatrixPoint_dist_eq {D : List (List ℕ)} {hD : IsMetricMatrix D}
    (x y : MetricMatrixPoint D hD) :
    dist x y = (Cslib.Complexity.TSP.dist D x.idx y.idx : ℝ) := by
  rfl

/-- Convert a list of valid indices `S : List ℕ` into a `Finset (MetricMatrixPoint D hD)`. -/
def listToMetricFinset {D : List (List ℕ)} (hD : IsMetricMatrix D) (S : List ℕ)
    (hS : ∀ i ∈ S, i < D.length) : Finset (MetricMatrixPoint D hD) :=
  (S.pmap (fun i hi ↦ MetricMatrixPoint.mk ⟨i, hi⟩) hS).toFinset

/-- Membership in `listToMetricFinset`. -/
theorem mem_listToMetricFinset {D : List (List ℕ)} {hD : IsMetricMatrix D} {S : List ℕ}
    {hS : ∀ i ∈ S, i < D.length} {x : MetricMatrixPoint D hD} :
    x ∈ listToMetricFinset hD S hS ↔ (x.idx : ℕ) ∈ S := by
  simp only [listToMetricFinset, List.mem_toFinset, List.mem_pmap]
  constructor
  · rintro ⟨i, hi, hEq⟩
    exact congrArg (fun p : MetricMatrixPoint D hD ↦ (p.idx : ℕ)) hEq ▸ hi
  · intro hx
    exact ⟨x.idx, hx, rfl⟩

/-- Cardinality of `listToMetricFinset` for a duplicate-free list `S`. -/
theorem card_listToMetricFinset {D : List (List ℕ)} (hD : IsMetricMatrix D) {S : List ℕ}
    (hnd : S.Nodup) (hS : ∀ i ∈ S, i < D.length) :
    (listToMetricFinset hD S hS).card = S.length := by
  have hnd' : (S.pmap (fun i hi ↦ (MetricMatrixPoint.mk (hD := hD) ⟨i, hi⟩)) hS).Nodup := by
    refine List.Nodup.pmap (fun a _ b _ hab ↦ ?_) hnd
    exact congrArg (fun p : MetricMatrixPoint D hD ↦ (p.idx : ℕ)) hab
  rw [listToMetricFinset, List.toFinset_card_of_nodup hnd', List.length_pmap]

/-- Executable point $c$-dispersion cost on a distance matrix `D` and index list `S`:
sorts the distances from `p` to `S \ {p}` via insertion sort and sums the first `c` entries. -/
def matrixPointCost (c : ℕ) (D : List (List ℕ)) (p : ℕ) (S : List ℕ) : ℕ :=
  ((((S.filter (fun q ↦ decide (q ≠ p))).map
    (fun q ↦ Cslib.Complexity.TSP.dist D p q)).insertionSort (· ≤ ·)).take c).sum

/-- Minimum of a nonempty list of natural numbers, returning `0` on `[]`. -/
def listMinNat : List ℕ → ℕ
  | [] => 0
  | a :: l => l.foldl min a

/-- Executable set $c$-dispersion cost on a distance matrix `D` and index list `S`. -/
def matrixDispersionCost (c : ℕ) (D : List (List ℕ)) (S : List ℕ) : ℕ :=
  listMinNat (S.map (fun p ↦ matrixPointCost c D p S))

/-- `listMinNat l ≤ x` for every `x ∈ l`. -/
theorem listMinNat_le_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : listMinNat l ≤ x := by
  cases l with
  | nil => cases hx
  | cons a t =>
    simp only [listMinNat]
    have hfold : ∀ (acc : ℕ) (xs : List ℕ),
        xs.foldl min acc ≤ acc ∧ ∀ y ∈ xs, xs.foldl min acc ≤ y := by
      intro acc xs
      induction xs generalizing acc with
      | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons b bs ih =>
        have hstep := ih (min acc b)
        refine ⟨hstep.1.trans (min_le_left _ _), fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hstep.1.trans (min_le_right _ _)
        · exact hstep.2 y hy'
    rcases List.mem_cons.mp hx with hxa | hxt
    · rw [hxa]; exact (hfold a t).1
    · exact (hfold a t).2 x hxt

/-- `b ≤ listMinNat l` whenever `l ≠ []` and `b ≤ x` for every `x ∈ l`. -/
theorem le_listMinNat {l : List ℕ} {b : ℕ} (hne : l ≠ []) (h : ∀ x ∈ l, b ≤ x) :
    b ≤ listMinNat l := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
    simp only [listMinNat]
    have hfold : ∀ (acc : ℕ) (xs : List ℕ), b ≤ acc → (∀ y ∈ xs, b ≤ y) → b ≤ xs.foldl min acc := by
      intro acc xs
      induction xs generalizing acc with
      | nil => intro ha _; exact ha
      | cons y ys ih =>
        intro ha hys
        exact ih (min acc y) (le_min ha (hys y (List.mem_cons_self ..)))
          fun z hz ↦ hys z (List.mem_cons_of_mem y hz)
    exact hfold a t (h a (List.mem_cons_self ..)) fun y hy ↦ h y (List.mem_cons_of_mem a hy)

/-- Every nonempty list achieves `listMinNat`. -/
theorem exists_mem_eq_listMinNat {l : List ℕ} (hne : l ≠ []) :
    ∃ x ∈ l, listMinNat l = x := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
    simp only [listMinNat]
    have hfold : ∀ (acc : ℕ) (xs : List ℕ),
        xs.foldl min acc = acc ∨ ∃ y ∈ xs, xs.foldl min acc = y := by
      intro acc xs
      induction xs generalizing acc with
      | nil => exact Or.inl rfl
      | cons y ys ih =>
        rcases ih (min acc y) with h | ⟨z, hz, hzeq⟩
        · rw [List.foldl_cons, h]
          rcases le_total acc y with hle | hle
          · exact Or.inl (min_eq_left hle)
          · exact Or.inr ⟨y, List.mem_cons_self .., min_eq_right hle⟩
        · exact Or.inr ⟨z, List.mem_cons_of_mem y hz, by simpa only [List.foldl_cons] using hzeq⟩
    rcases hfold a t with h | ⟨y, hy, hyeq⟩
    · exact ⟨a, List.mem_cons_self .., h⟩
    · exact ⟨y, List.mem_cons_of_mem a hy, hyeq⟩

private lemma list_sum_map_natCast (l : List ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).sum = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

/-- Exact equivalence between `matrixPointCost` and `pointDispersionCost` on
`MetricMatrixPoint D hD`. -/
theorem matrixPointCost_cast_eq {c : ℕ} {D : List (List ℕ)} (hD : IsMetricMatrix D)
    {p : MetricMatrixPoint D hD} {S : List ℕ} (hnd : S.Nodup)
    (hS : ∀ i ∈ S, i < D.length) (hcard : c + 1 ≤ S.length) :
    ((matrixPointCost c D p.idx S : ℕ) : ℝ) =
      pointDispersionCost c p (listToMetricFinset hD S hS) := by
  let S' : List ℕ := S.filter (fun q ↦ decide (q ≠ (p.idx : ℕ)))
  have hS'_sub : ∀ i ∈ S', i < D.length := fun i hi ↦ hS i (List.mem_filter.mp hi).1
  let l : List (MetricMatrixPoint D hD) := S'.pmap (fun i hi ↦ MetricMatrixPoint.mk ⟨i, hi⟩) hS'_sub
  have hl_nodup : l.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ hab ↦ ?_) (hnd.filter _)
    exact congrArg (fun x : MetricMatrixPoint D hD ↦ (x.idx : ℕ)) hab
  have hl_mem : ∀ q, q ∈ l ↔ q ∈ listToMetricFinset hD S hS ∧ q ≠ p := by
    intro q
    simp only [l, S', List.mem_pmap, List.mem_filter, decide_eq_true_eq, mem_listToMetricFinset]
    constructor
    · rintro ⟨i, ⟨hiS, hip⟩, hEq⟩
      have hiq : i = (q.idx : ℕ) :=
        congrArg (fun x : MetricMatrixPoint D hD ↦ (x.idx : ℕ)) hEq
      exact ⟨hiq ▸ hiS, fun h ↦ hip (hiq.trans (congrArg (fun x : MetricMatrixPoint D hD ↦
        (x.idx : ℕ)) h))⟩
    · rintro ⟨hqS, hqp⟩
      refine ⟨q.idx, ⟨hqS, fun h ↦ hqp (MetricMatrixPoint.ext (Fin.ext h))⟩, rfl⟩
  have hl_len : c ≤ l.length := by
    have hcard_eq : l.length = ((listToMetricFinset hD S hS).erase p).card := by
      have htoF : l.toFinset = (listToMetricFinset hD S hS).erase p := by
        ext q
        simp [List.mem_toFinset, hl_mem, Finset.mem_erase, and_comm]
      rw [← htoF, List.toFinset_card_of_nodup hl_nodup]
    rw [hcard_eq]
    have hfull := card_listToMetricFinset hD hnd hS
    by_cases hp : p ∈ listToMetricFinset hD S hS
    · rw [Finset.card_erase_of_mem hp, hfull]; omega
    · rw [Finset.erase_eq_of_notMem hp, hfull]; omega
  rw [pointDispersionCost_eq_sum_take_sort hl_nodup hl_mem hl_len]
  have hmap_cast :
      l.map (dist p) =
        (S'.map (fun q ↦ Cslib.Complexity.TSP.dist D p.idx q)).map (Nat.cast : ℕ → ℝ) := by
    have hpmap : ∀ (xs : List ℕ) (hxs : ∀ i ∈ xs, i < D.length),
        (xs.pmap (fun i hi ↦ MetricMatrixPoint.mk (hD := hD) ⟨i, hi⟩) hxs).map (dist p) =
          (xs.map (fun q ↦ Cslib.Complexity.TSP.dist D p.idx q)).map (Nat.cast : ℕ → ℝ) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hxs
        simp only [List.pmap, List.map_cons]
        exact congrArg (List.cons _) (ih fun i hi ↦ hxs i (List.mem_cons_of_mem a hi))
    exact hpmap S' hS'_sub
  set ns : List ℕ := S'.map (fun q ↦ Cslib.Complexity.TSP.dist D p.idx q)
  have hsort_nat : ns.mergeSort (fun a b ↦ decide (a ≤ b)) = ns.insertionSort (· ≤ ·) :=
    List.mergeSort_decide_eq_insertionSort (· ≤ ·) (fun _ _ _ ↦ le_trans) le_total ns
  have hsort_cast :
      (ns.map (Nat.cast : ℕ → ℝ)).mergeSort (· ≤ ·) =
        (ns.insertionSort (· ≤ ·)).map (Nat.cast : ℕ → ℝ) := by
    have hperm :
        ((ns.map (Nat.cast : ℕ → ℝ)).mergeSort (· ≤ ·)).Perm
          ((ns.insertionSort (· ≤ ·)).map (Nat.cast : ℕ → ℝ)) :=
      (List.mergeSort_perm _ _).trans ((List.perm_insertionSort (· ≤ ·) ns).symm.map _)
    have hs1 : ((ns.map (Nat.cast : ℕ → ℝ)).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
      List.pairwise_mergeSort' (· ≤ ·) _
    have hs2 : ((ns.insertionSort (· ≤ ·)).map (Nat.cast : ℕ → ℝ)).Pairwise (· ≤ ·) := by
      rw [← hsort_nat]
      have hpw : (ns.mergeSort (fun a b ↦ decide (a ≤ b))).Pairwise (· ≤ ·) :=
        List.pairwise_mergeSort' (· ≤ ·) ns
      exact List.pairwise_map.mpr (hpw.imp fun h ↦ Nat.cast_le.mpr h)
    exact hperm.eq_of_pairwise' hs1 hs2
  rw [hmap_cast, hsort_cast, ← List.map_take, list_sum_map_natCast]
  rfl

/-- Exact equivalence between `matrixDispersionCost` and `dispersionCost` on
`MetricMatrixPoint D hD`. -/
theorem matrixDispersionCost_cast_eq {c : ℕ} {D : List (List ℕ)} (hD : IsMetricMatrix D)
    {S : List ℕ} (hnd : S.Nodup) (hS : ∀ i ∈ S, i < D.length) (hcard : c + 1 ≤ S.length) :
    ((matrixDispersionCost c D S : ℕ) : ℝ) =
      dispersionCost c (listToMetricFinset hD S hS) := by
  have hSne : S ≠ [] := by intro h; subst h; simp at hcard
  have hFne : (listToMetricFinset hD S hS).Nonempty := by
    rw [← Finset.card_pos, card_listToMetricFinset hD hnd hS]; omega
  apply le_antisymm
  · refine le_dispersionCost hFne fun x hx ↦ ?_
    have hxS : (x.idx : ℕ) ∈ S := mem_listToMetricFinset.mp hx
    rw [← matrixPointCost_cast_eq hD hnd hS hcard]
    exact Nat.cast_le.mpr (listMinNat_le_of_mem (List.mem_map.mpr ⟨x.idx, hxS, rfl⟩))
  · obtain ⟨v, hv, hveq⟩ := exists_mem_eq_listMinNat (List.map_eq_nil_iff.not.mpr hSne)
    obtain ⟨i, hiS, rfl⟩ := List.mem_map.mp hv
    rw [matrixDispersionCost, hveq]
    let x : MetricMatrixPoint D hD := ⟨⟨i, hS i hiS⟩⟩
    have hxF : x ∈ listToMetricFinset hD S hS := mem_listToMetricFinset.mpr hiS
    rw [matrixPointCost_cast_eq hD (p := x) hnd hS hcard]
    exact dispersionCost_le_pointDispersionCost hxF

/-! ### `MultiTapeTM` Polynomial-Time Computability of Matrix Dispersion Costs -/

/-- `listMinNat` is `MultiTapeTM` polynomial-time computable on binary-encoded lists of naturals. -/
@[fun_prop]
theorem computableInPolyTime_listMinNat :
    ComputableInPolyTime listMinNat (encList encNat) encNat := by
  have hmin : ComputableInPolyTime (fun p : ℕ × ℕ ↦ min p.1 p.2)
      (encPair encNat encNat) encNat := by
    have hite : ComputableInPolyTime (fun p : ℕ × ℕ ↦ if decide (p.1 ≤ p.2) then p.1 else p.2)
        (encPair encNat encNat) encNat :=
      binary_le.ite (fst _ _) (snd _ _)
    have heq : (fun p : ℕ × ℕ ↦ if decide (p.1 ≤ p.2) then p.1 else p.2) =
        fun p : ℕ × ℕ ↦ min p.1 p.2 := by
      ext p
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)]
    rwa [heq] at hite
  have hfold : ComputableInPolyTime (fun l : List ℕ ↦ l.tail.foldl min (l.headD 0))
      (encList encNat) encNat := by
    refine (foldl_spec (listTail encNat) (headD 0) hmin
      (fun l _ acc ↦ acc = l.headD 0 ∨ acc ∈ l)
      (fun _ ↦ Or.inl rfl)
      (fun l consumed acc y hpref hacc ↦ ?_)
      ((id' (encIn := encList encNat)).polyBounded_length.add (.const (encNat 0).length))
      (fun l _ acc _ hacc ↦ ?_)).1
    · have hy_tail : y ∈ l.tail := hpref.subset (by simp)
      have hy_mem : y ∈ l := List.mem_of_mem_tail hy_tail
      rcases le_total acc y with hle | hle
      · rw [min_eq_left hle]; exact hacc
      · rw [min_eq_right hle]; exact Or.inr hy_mem
    · rcases hacc with rfl | hmem
      · cases l with
        | nil => simp
        | cons a t =>
          have hle := length_le_encList_of_mem encNat (List.mem_cons_self (a := a) (l := t))
          exact hle.trans (Nat.le_add_right _ _)
      · exact (length_le_encList_of_mem encNat hmem).trans (Nat.le_add_right _ _)
  have hite : ComputableInPolyTime
      (fun l : List ℕ ↦ if l.isEmpty then 0 else l.tail.foldl min (l.headD 0))
      (encList encNat) encNat :=
    (listIsEmpty' encNat).ite (const 0) hfold
  have heq : (fun l : List ℕ ↦ if l.isEmpty then 0 else l.tail.foldl min (l.headD 0)) =
      listMinNat := by
    ext l
    cases l <;> rfl
  rwa [heq] at hite

/-- `matrixPointCost c` is `MultiTapeTM` polynomial-time computable (with unary point indices and
binary distances). -/
@[fun_prop]
theorem computableInPolyTime_matrixPointCost (c : ℕ) :
    ComputableInPolyTime
      (fun r : (List (List ℕ) × ℕ) × List ℕ ↦ matrixPointCost c r.1.1 r.1.2 r.2)
      (encPair (encPair (encList (encList encNat)) encUnary) (encList encUnary)) encNat := by
  let encR := encPair (encPair (encList (encList encNat)) encUnary) (encList encUnary)
  have hD : ComputableInPolyTime (fun r : (List (List ℕ) × ℕ) × List ℕ ↦ r.1.1)
      encR (encList (encList encNat)) := by fun_prop
  have hp : ComputableInPolyTime (fun r : (List (List ℕ) × ℕ) × List ℕ ↦ r.1.2)
      encR encUnary := by fun_prop
  have hS : ComputableInPolyTime (fun r : (List (List ℕ) × ℕ) × List ℕ ↦ r.2)
      encR (encList encUnary) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun r : (List (List ℕ) × ℕ) × List ℕ ↦ r.2.filter (fun q ↦ decide (q ≠ r.1.2)))
      encR (encList encUnary) :=
    filterWithInput hS (decide_ne (snd _ _) (hp.comp (fst _ _)))
  have hdist : ComputableInPolyTime
      (fun t : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
        Cslib.Complexity.TSP.dist t.1.1.1 t.1.1.2 t.2)
      (encPair encR encUnary) encNat := by
    have hrow : ComputableInPolyTime
        (fun t : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ t.1.1.1.getD t.1.1.2 [])
        (encPair encR encUnary) (encList encNat) :=
      listGetDWithInput (hD.comp (fst _ _)) (hp.comp (fst _ _)) []
    exact listGetDWithInput hrow (snd _ _) 0
  have hmapped : ComputableInPolyTime
      (fun r : (List (List ℕ) × ℕ) × List ℕ ↦
        (r.2.filter (fun q ↦ decide (q ≠ r.1.2))).map
          (fun q ↦ Cslib.Complexity.TSP.dist r.1.1 r.1.2 q))
      encR (encList encNat) :=
    mapWithInput hfilt hdist
  have hsort : ComputableInPolyTime
      (fun r : (List (List ℕ) × ℕ) × List ℕ ↦
        ((r.2.filter (fun q ↦ decide (q ≠ r.1.2))).map
          (fun q ↦ Cslib.Complexity.TSP.dist r.1.1 r.1.2 q)).insertionSort (· ≤ ·))
      encR (encList encNat) :=
    insertionSortWithInput hmapped
      (binary_le' (by fun_prop) (by fun_prop))
  have htake : ComputableInPolyTime
      (fun r : (List (List ℕ) × ℕ) × List ℕ ↦
        (((r.2.filter (fun q ↦ decide (q ≠ r.1.2))).map
          (fun q ↦ Cslib.Complexity.TSP.dist r.1.1 r.1.2 q)).insertionSort (· ≤ ·)).take c)
      encR (encList encNat) :=
    listTakeWithInput hsort (const c)
  exact binary_sum.comp htake

/-- `matrixDispersionCost c` is `MultiTapeTM` polynomial-time computable (with unary point indices
and binary distances). -/
@[fun_prop]
theorem computableInPolyTime_matrixDispersionCost (c : ℕ) :
    ComputableInPolyTime
      (fun r : List (List ℕ) × List ℕ ↦ matrixDispersionCost c r.1 r.2)
      (encPair (encList (encList encNat)) (encList encUnary)) encNat := by
  let encR := encPair (encList (encList encNat)) (encList encUnary)
  have hcosts : ComputableInPolyTime
      (fun r : List (List ℕ) × List ℕ ↦ r.2.map (fun p ↦ matrixPointCost c r.1 p r.2))
      encR (encList encNat) :=
    mapWithInput (snd _ _)
      ((computableInPolyTime_matrixPointCost c).comp
        (g := fun t : (List (List ℕ) × List ℕ) × ℕ ↦ ((t.1.1, t.2), t.1.2))
        (by fun_prop))
  exact computableInPolyTime_listMinNat.comp hcosts

end Papers.arxiv_2105_09313
