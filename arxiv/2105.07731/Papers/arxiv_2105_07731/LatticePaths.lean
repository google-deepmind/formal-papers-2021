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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Multidimensional Lattice Paths, Ferrers Projections, Restricted Partitions, and Fiber Degeneracy

This module develops under standard Lean axioms the multidimensional lattice-path combinatorics,
face and prefix projections, Ferrers partition sequences, enclosed hypervolumes, recursive
restricted partition sequences, and exact fiber-degeneracy product formulas underlying the
enumeration of multi-hop paths in one-dimensional random geometric graphs (`arXiv:2105.07731v2`).

## Main declarations (`namespace Papers.arxiv_2105_07731`)
- `hyperrectLattice`, `stdBasisStep`, `stepLatticePaths`, `boxLatticePaths`,
  `boxLatticePathsEquivStepPaths`, `card_boxLatticePaths`, `card_boxLatticePaths_two`.
- `faceProjection`, `ferrersSeq`, `ferrersSeq2D`, `ferrersCompl2D`, `partMult`, `seqDot`,
  `boxLatticePathsTwoEquivMult`, `initProjection`, `unitCell`, `unitCellFace`, `cellsUnderPath`,
  `pathVolume`, `nthOccurrence`, `restrictedPartSeq`, `pathVolume_eq_seqDot`.
- `card_filter_initProjection_faceProjection`, `card_filter_initProjection_faceProjection_succ`,
  `examplePath4`, `degeneracy_examplePath4`.

## Source correspondence (`1d.tex`, `arXiv:2105.07731v2`)
- Eq. (2.1) (`1d.tex:204-206`), Definition 3.1 (`1d.tex:340-343`), Definition 3.2
  (`1d.tex:344-350`), Eq. (3.4) (`1d.tex:358-361`): `hyperrectLattice`, `stdBasisStep`,
  `stepLatticePaths`, `boxLatticePaths`, `mem_boxLatticePaths_iff_ofList_eq`,
  `boxLatticePathsEquivStepPaths`, `card_boxLatticePaths`, `card_boxLatticePaths_two`.
- Section 3.2.1 (`1d.tex:372-380`), Eq. (3.5) (`1d.tex:376-378`): `faceProjection`,
  `faceProjection_mem_boxLatticePaths`, `filter_map_stdBasisStep_mem_stepLatticePaths`,
  `ferrersSeq`, `sum_ferrersSeq_add_sum_ferrersSeq_swap`, `ferrersSeq2D`, `ferrersCompl2D`,
  `partMult`, `seqDot`, `boxLatticePathsTwoEquivMult`.
- Section 3.2.2 (`1d.tex:386-400`), Eq. (3.8) (`1d.tex:398-400`), Eqs. (3.9)--(3.14)
  (`1d.tex:405-424`): `initProjection`, `unitCell`, `unitCellFace`, `cellsUnderPath`,
  `pathVolume`, `isLowerSet_cellsUnderPath_two_reflect`, `not_isLowerSet_cellsUnderPath_witness`,
  `nthOccurrence`, `lt_getD_ferrersSeq_iff_nthOccurrence_lt`,
  `mem_cellsUnderPath_iff_nthOccurrence`, `mem_cellsUnderPath_iff_adjacent`,
  `pathVolume_swapped_indices_counterexample`, `restrictedPartSeq`, `pathVolume_eq_seqDot`.
- Section 3.4 (`1d.tex:471-485`), Eq. (4.9) (`1d.tex:581-583`):
  `card_filter_initProjection_faceProjection_succ`, `card_filter_initProjection_faceProjection`,
  `examplePath4`, `examplePath4_mem_boxLatticePaths`, `ferrersSeq_examplePath4`,
  `restrictedPartSeq_init_examplePath4`, `restrictedPartSeq_examplePath4`,
  `pathVolume_examplePath4`, `degeneracy_examplePath4`.

## Formalization Notes
- In Section 3.2.2, Eq. (3.8) (`1d.tex:398-400`), the printed formula defining $V(\Pi_{k-1})$
  writes 2D face projections $\mathrm{cell}_{u,v}(x_1, \dots, x_{k-1})$ with
  $x_v < \pi_{u,v}(x_u)$ for $1 \le u < v \le k - 1$, collapsing non-$(u,v)$ coordinates when
  $k \ge 4$ and transposing $x_u, x_v$ relative to the convention throughout Eqs. (3.9)--(3.14) and
  Section 3.4 that $\pi_{u,v}$ has $m_v$ parts bounded by $m_u$. Counting $(k - 1)$-dimensional
  unit cells with $x_u < \pi_{u,v}(x_v)$ matches Eqs. (3.9)--(3.14) (`pathVolume_eq_seqDot`); on
  $d = 2$, $m = (1, 2)$, and $w = (e_1, e_2, e_2)$, the intended condition gives area $2$ whereas
  $x_v < \pi_{u,v}(x_u)$ gives $1$ (`pathVolume_swapped_indices_counterexample`).
-/

public section
namespace Papers.arxiv_2105_07731

/-! ### 1. Hyperrectangular Lattice and Multidimensional Lattice Paths -/
/-- The $d$-dimensional hyperrectangular integer lattice $\prod_i \{0, \dots, m_i\}$. -/
@[expose] def hyperrectLattice {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (0 : ℤ) (m i)
theorem hyperrectLattice_def {d : ℕ} (m : Fin d → ℕ) :
    hyperrectLattice m = Fintype.piFinset fun i ↦ Finset.Icc (0 : ℤ) (m i) := rfl
@[simp, grind =] theorem mem_hyperrectLattice {d : ℕ} {m : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ hyperrectLattice m ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ (m i : ℤ) := by simp [hyperrectLattice]
@[simp, grind =] theorem card_hyperrectLattice {d : ℕ} (m : Fin d → ℕ) :
    (hyperrectLattice m).card = ∏ i : Fin d, (m i + 1) := by
  rw [hyperrectLattice_def, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega
/-- The $i$-th standard basis step vector $e_i \in \mathbb{Z}^d$. -/
@[expose] def stdBasisStep (d : ℕ) (i : Fin d) : Fin d → ℤ := Pi.single i 1
theorem stdBasisStep_def (d : ℕ) (i : Fin d) : stdBasisStep d i = Pi.single i 1 := rfl
@[simp, grind =] theorem stdBasisStep_apply (d : ℕ) (i j : Fin d) :
    stdBasisStep d i j = if j = i then 1 else 0 := by simp [stdBasisStep_def, Pi.single_apply]
theorem stdBasisStep_injective (d : ℕ) : Function.Injective (stdBasisStep d) := fun i j h ↦ by
  have hi := congrFun h j; simp only [stdBasisStep_apply, ↓reduceIte] at hi
  split_ifs at hi with hij
  · exact hij.symm
  · omega
/-- Lattice step paths in $\mathbb{Z}^d$ from $A$ to $\Omega$ with `len` steps in $S$. -/
@[expose] def stepLatticePaths {d : ℕ} (A Ω : Fin d → ℤ) (S : Set (Fin d → ℤ)) (len : ℕ) :
    Set (List (Fin d → ℤ)) :=
  {steps | steps.length = len ∧ (∀ s ∈ steps, s ∈ S) ∧ A + steps.sum = Ω}
theorem stepLatticePaths_def {d : ℕ} (A Ω : Fin d → ℤ) (S : Set (Fin d → ℤ)) (len : ℕ) :
    stepLatticePaths A Ω S len =
      {steps | steps.length = len ∧ (∀ s ∈ steps, s ∈ S) ∧ A + steps.sum = Ω} := rfl
@[simp, grind =] theorem mem_stepLatticePaths {d : ℕ} {A Ω : Fin d → ℤ} {S : Set (Fin d → ℤ)}
    {len : ℕ} {steps : List (Fin d → ℤ)} :
    steps ∈ stepLatticePaths A Ω S len ↔
      steps.length = len ∧ (∀ s ∈ steps, s ∈ S) ∧ A + steps.sum = Ω := Iff.rfl
private theorem length_eq_sum_count {d : ℕ} (w : List (Fin d)) :
    w.length = ∑ i : Fin d, w.count i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hcnt : ∀ i : Fin d, (a :: w).count i = w.count i + if i = a then 1 else 0 := fun i ↦ by
      by_cases hia : i = a; · subst hia; simp
      rw [ite_eq_right hia, add_zero, List.count_cons_of_ne (Ne.symm hia)]
    simp_rw [List.length_cons, ih, hcnt, Finset.sum_add_distrib]; simp
/-- Directed box lattice paths from $0$ to $m$ in $\mathbb{Z}^d$, represented as words
`w : List (Fin d)` in which each coordinate direction `i` occurs `m i` times. -/
def boxLatticePaths {d : ℕ} (m : Fin d → ℕ) : Finset (List (Fin d)) :=
  ((Finset.univ : Finset (Fin (∑ i, m i) → Fin d)).map
    ⟨List.ofFn, List.ofFn_injective⟩).filter fun w ↦ ∀ i : Fin d, w.count i = m i
theorem boxLatticePaths_def {d : ℕ} (m : Fin d → ℕ) :
    boxLatticePaths m = ((Finset.univ : Finset (Fin (∑ i, m i) → Fin d)).map
        ⟨List.ofFn, List.ofFn_injective⟩).filter fun w ↦ ∀ i : Fin d, w.count i = m i := by rfl
@[simp, grind =] theorem mem_boxLatticePaths {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)} :
    w ∈ boxLatticePaths m ↔ ∀ i : Fin d, w.count i = m i := by
  rw [boxLatticePaths_def, Finset.mem_filter, Finset.mem_map]
  refine ⟨fun h ↦ h.2, fun hw ↦ ⟨?_, hw⟩⟩
  have hlen : w.length = ∑ i : Fin d, m i :=
    (length_eq_sum_count w).trans (Finset.sum_congr rfl fun i _ ↦ hw i)
  exact ⟨fun k ↦ w[k.1]'(by omega), Finset.mem_univ _,
    List.ext_getElem (by simp [hlen]) fun n _ _ ↦ by simp⟩
theorem length_of_mem_boxLatticePaths {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)}
    (hw : w ∈ boxLatticePaths m) : w.length = ∑ i : Fin d, m i :=
  (length_eq_sum_count w).trans (Finset.sum_congr rfl fun i _ ↦ mem_boxLatticePaths.mp hw i)
/-- Multiset permutation characterization of `boxLatticePaths m`. -/
theorem mem_boxLatticePaths_iff_ofList_eq {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)} :
    w ∈ boxLatticePaths m ↔ Multiset.ofList w = ∑ i : Fin d, Multiset.replicate (m i) i := by
  rw [mem_boxLatticePaths, Multiset.ext]
  refine forall_congr' fun i ↦ ?_
  rw [Multiset.coe_count, Multiset.count_sum']
  simp only [Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private theorem sum_map_stdBasisStep_apply {d : ℕ} (w : List (Fin d)) (i : Fin d) :
    (w.map (stdBasisStep d)).sum i = (w.count i : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, stdBasisStep_apply, ih]
    by_cases hia : i = a
    · subst hia; simp; omega
    · rw [ite_eq_right hia, List.count_cons_of_ne (Ne.symm hia)]; omega
private def stepIndex {d : ℕ} (s : Fin d → ℤ) : Option (Fin d) :=
  (List.finRange d).find? fun i ↦ stdBasisStep d i == s
private theorem stepIndex_stdBasisStep (d : ℕ) (i : Fin d) :
    stepIndex (stdBasisStep d i) = some i := by
  unfold stepIndex
  cases h : List.find? (fun j ↦ stdBasisStep d j == stdBasisStep d i) (List.finRange d) with
  | none => have hfalse := List.find?_eq_none.mp h i (List.mem_finRange i); simp at hfalse
  | some j =>
    have hp := @List.find?_some _ (fun j ↦ stdBasisStep d j == stdBasisStep d i) _ _ h
    exact congrArg some (stdBasisStep_injective d (beq_iff_eq.mp hp))
private theorem map_stdBasisStep_filterMap_stepIndex {d : ℕ} {steps : List (Fin d → ℤ)}
    (hs : ∀ s ∈ steps, s ∈ Set.range (stdBasisStep d)) :
    (steps.filterMap stepIndex).map (stdBasisStep d) = steps := by
  induction steps with
  | nil => rfl
  | cons s tl ih =>
    obtain ⟨i, rfl⟩ := hs s List.mem_cons_self
    rw [List.filterMap_cons, stepIndex_stdBasisStep, List.map_cons,
      ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)]
/-- Canonical equivalence between `boxLatticePaths m` and unit-basis `stepLatticePaths` from `0`
to `fun i ↦ (m i : ℤ)` of length `∑ i, m i`. -/
def boxLatticePathsEquivStepPaths {d : ℕ} (m : Fin d → ℕ) : {w // w ∈ boxLatticePaths m} ≃
      stepLatticePaths 0 (fun i ↦ (m i : ℤ)) (Set.range (stdBasisStep d)) (∑ i, m i) where
  toFun w := ⟨w.1.map (stdBasisStep d), by
    rw [mem_stepLatticePaths, List.length_map, length_of_mem_boxLatticePaths w.2, zero_add]
    refine ⟨rfl, fun s hs ↦ ?_, funext fun i ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; exact ⟨i, rfl⟩
    · rw [sum_map_stdBasisStep_apply, (mem_boxLatticePaths.mp w.2) i]⟩
  invFun steps := ⟨steps.1.filterMap stepIndex, by
    obtain ⟨_, hmem, hsum⟩ := mem_stepLatticePaths.mp steps.2; rw [zero_add] at hsum
    refine mem_boxLatticePaths.mpr fun i ↦ Nat.cast_inj (R := ℤ).mp ?_
    rw [← sum_map_stdBasisStep_apply, map_stdBasisStep_filterMap_stepIndex hmem, congrFun hsum i]⟩
  left_inv w := Subtype.ext <| by
    dsimp only; rw [List.filterMap_map, show (stepIndex ∘ stdBasisStep d) = some from
      funext (stepIndex_stdBasisStep d), List.filterMap_some]
  right_inv steps :=
    Subtype.ext (map_stdBasisStep_filterMap_stepIndex (mem_stepLatticePaths.mp steps.2).2.1)
private theorem sum_update_pred {d : ℕ} {m : Fin d → ℕ} {a : Fin d} (hma : 1 ≤ m a) :
    ∑ i : Fin d, Function.update m a (m a - 1) i + 1 = ∑ i : Fin d, m i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ m (Finset.mem_univ a), Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
  omega
private theorem multinomial_pascal_sum {d : ℕ} (m : Fin d → ℕ) {N : ℕ}
    (hN : ∑ i : Fin d, m i = N + 1) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ 1 ≤ m a),
        Nat.multinomial Finset.univ (Function.update m a (m a - 1)) =
      Nat.multinomial Finset.univ m := by
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun (i : Fin d) _ ↦ Nat.factorial_pos (m i))
  rw [Nat.multinomial_spec, hN, Finset.mul_sum]
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin d ↦ 1 ≤ m a),
      (∏ i : Fin d, Nat.factorial (m i)) *
        Nat.multinomial Finset.univ (Function.update m a (m a - 1)) =
        m a * Nat.factorial N := fun a ha ↦ by
    have hma : 1 ≤ m a := (Finset.mem_filter.mp ha).2
    have hsum_upd : ∑ i : Fin d, Function.update m a (m a - 1) i = N := by
      have := sum_update_pred hma; omega
    have hrest : ∏ i ∈ Finset.univ.erase a, Nat.factorial (Function.update m a (m a - 1) i) =
        ∏ i ∈ Finset.univ.erase a, Nat.factorial (m i) := Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hfac : Nat.factorial (m a) = m a * Nat.factorial (m a - 1) := by
      cases h : m a with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    have hprod_upd : ∏ i : Fin d, Nat.factorial (m i) =
        m a * ∏ i : Fin d, Nat.factorial (Function.update m a (m a - 1) i) := by
      rw [← Finset.mul_prod_erase _ (fun i ↦ Nat.factorial (m i)) (Finset.mem_univ a),
        ← Finset.mul_prod_erase _
          (fun i ↦ Nat.factorial (Function.update m a (m a - 1) i)) (Finset.mem_univ a),
        Function.update_self, hrest, hfac, mul_assoc]
    rw [hprod_upd, mul_assoc, Nat.multinomial_spec, hsum_upd]
  rw [Finset.sum_congr rfl hterm]
  have hsum_all : ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ 1 ≤ m a), m a * Nat.factorial N =
      ∑ a : Fin d, m a * Nat.factorial N := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [show m a = 0 by omega]
  rw [hsum_all, ← Finset.sum_mul, hN, Nat.factorial_succ]
private theorem card_boxLatticePaths_aux : ∀ (N : ℕ) {d : ℕ} (m : Fin d → ℕ),
      ∑ i : Fin d, m i = N → (boxLatticePaths m).card = Nat.multinomial Finset.univ m
  | 0, d, m, hN => by
    have hm0 : ∀ i : Fin d, m i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hN.le)
    have hset : boxLatticePaths m = {[]} := Finset.ext fun w ↦ by
      simp only [mem_boxLatticePaths, Finset.mem_singleton]
      exact ⟨fun hw ↦ List.eq_nil_of_length_eq_zero (by rw [length_eq_sum_count]; simp [hw, hm0]),
        fun hw ↦ by subst hw; simpa using fun i ↦ (hm0 i).symm⟩
    rw [hset, Finset.card_singleton, Nat.multinomial, hN]; simp [hm0]
  | N + 1, d, m, hN => by
    let S := Finset.univ.filter fun a : Fin d ↦ 1 ≤ m a
    let piece (a : Fin d) : Finset (List (Fin d)) :=
      (boxLatticePaths (Function.update m a (m a - 1))).map
        ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩
    have hdecomp : boxLatticePaths m = S.biUnion piece := Finset.ext fun w ↦ by
      simp only [mem_boxLatticePaths, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_map, S, piece]
      refine ⟨fun hw ↦ ?_, fun ⟨a, _, u, hu, hcons⟩ i ↦ ?_⟩
      · have hlen : w.length = N + 1 := by
          rw [length_eq_sum_count, ← hN]; exact Finset.sum_congr rfl fun i _ ↦ hw i
        cases w with
        | nil => simp at hlen
        | cons a u =>
          refine ⟨a, by rw [← hw a]; simp, u, fun i ↦ ?_, rfl⟩; have hi := hw i
          by_cases hia : i = a
          · subst hia; simp only [List.count_cons_self] at hi; simp; omega
          · rw [List.count_cons_of_ne (Ne.symm hia)] at hi; rw [Function.update_of_ne hia, hi]
      · subst hcons; change List.count i (a :: u) = m i
        by_cases hia : i = a
        · subst hia; have hua := hu i; simp only [Function.update_self] at hua; simp [hua]; omega
        · rw [List.count_cons_of_ne (Ne.symm hia)]; simpa [Function.update_of_ne hia] using hu i
    have hdisj : (S : Set (Fin d)).PairwiseDisjoint piece := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun w hwa hwb ↦ by
        simp only [Finset.mem_map, piece] at hwa hwb
        obtain ⟨_, _, rfl⟩ := hwa; obtain ⟨_, _, hcons⟩ := hwb
        exact hab (List.cons.inj hcons).1.symm
    rw [hdecomp, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun a ha ↦ ?_,
      multinomial_pascal_sum m hN]
    rw [Finset.card_map]; apply card_boxLatticePaths_aux N
    have := sum_update_pred (Finset.mem_filter.mp ha).2; omega
/-- The number of directed box lattice paths in `boxLatticePaths m` equals the multinomial
coefficient $\binom{m_0 + \dots + m_{d-1}}{m_0, \dots, m_{d-1}}$. -/
@[simp, grind =] theorem card_boxLatticePaths {d : ℕ} (m : Fin d → ℕ) :
    (boxLatticePaths m).card = Nat.multinomial Finset.univ m :=
  card_boxLatticePaths_aux (∑ i, m i) m rfl
theorem card_boxLatticePaths_pos {d : ℕ} (m : Fin d → ℕ) : 0 < (boxLatticePaths m).card := by
  rw [card_boxLatticePaths]; exact Nat.multinomial_pos _ _
/-- In dimension $2$, `(boxLatticePaths ![m₁, m₂]).card = Nat.choose (m₁ + m₂) m₁`. -/
theorem card_boxLatticePaths_two (m₁ m₂ : ℕ) :
    (boxLatticePaths ![m₁, m₂]).card = Nat.choose (m₁ + m₂) m₁ := by
  rw [card_boxLatticePaths, Nat.multinomial_univ_two,
    Nat.choose_eq_factorial_div_factorial (Nat.le_add_right m₁ m₂), add_tsub_cancel_left]

/-! ### 2. Face Projections, Ferrers Sequences, Multiplicities, and Dot Product -/
/-- Projection of a $d$-dimensional lattice path word `w` onto the $2$-dimensional coordinate face
spanned by `(i, j)`, sending `i ↦ 0`, `j ↦ 1` (for `j ≠ i`), and dropping all other letters. -/
@[expose] def faceProjection {d : ℕ} (i j : Fin d) (w : List (Fin d)) : List (Fin 2) :=
  w.filterMap fun x ↦ if x = i then some 0 else if x = j then some 1 else none
theorem faceProjection_def {d : ℕ} (i j : Fin d) (w : List (Fin d)) : faceProjection i j w =
      w.filterMap fun x ↦ if x = i then some 0 else if x = j then some 1 else none := rfl
@[simp, grind =] theorem faceProjection_nil {d : ℕ} (i j : Fin d) :
    faceProjection i j [] = [] := rfl
@[simp, grind =] theorem faceProjection_cons {d : ℕ} (i j x : Fin d) (w : List (Fin d)) :
    faceProjection i j (x :: w) = if x = i then 0 :: faceProjection i j w
      else if x = j then 1 :: faceProjection i j w else faceProjection i j w := by
  rw [faceProjection_def, List.filterMap_cons, ← faceProjection_def]; split_ifs <;> rfl
@[simp, grind =] theorem faceProjection_append {d : ℕ} (i j : Fin d) (w₁ w₂ : List (Fin d)) :
    faceProjection i j (w₁ ++ w₂) = faceProjection i j w₁ ++ faceProjection i j w₂ := by
  simp [faceProjection_def]
@[simp, grind =] theorem count_zero_faceProjection {d : ℕ} (i j : Fin d) (w : List (Fin d)) :
    (faceProjection i j w).count 0 = w.count i := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [faceProjection_cons]; by_cases hxi : x = i
    · subst hxi; simp [ih]
    · rw [ite_eq_right hxi, List.count_cons_of_ne hxi]; split_ifs <;>
        simp [ih, (by decide : (1 : Fin 2) ≠ 0)]
theorem count_one_faceProjection {d : ℕ} {i j : Fin d} (hij : i ≠ j) (w : List (Fin d)) :
    (faceProjection i j w).count 1 = w.count j := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [faceProjection_cons]; by_cases hxi : x = i
    · subst hxi; rw [List.count_cons_of_ne hij]; simp [ih, (by decide : (0 : Fin 2) ≠ 1)]
    · rw [ite_eq_right hxi]; by_cases hxj : x = j
      · subst hxj; simp [ih]
      · rw [ite_eq_right hxj, List.count_cons_of_ne hxj, ih]
/-- Projecting `w ∈ boxLatticePaths m` onto face `(i, j)` (`i ≠ j`) gives a path in
`boxLatticePaths ![m i, m j]`. -/
theorem faceProjection_mem_boxLatticePaths {d : ℕ} {m : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j)
    {w : List (Fin d)} (hw : w ∈ boxLatticePaths m) :
    faceProjection i j w ∈ boxLatticePaths ![m i, m j] := by
  rw [mem_boxLatticePaths] at hw ⊢; intro k; fin_cases k <;>
    simp [count_one_faceProjection hij, hw]
/-- Step-path projection onto the $2$-dimensional face spanned by `{stdBasisStep d i,
stdBasisStep d j}` for `i ≠ j`. -/
theorem filter_map_stdBasisStep_mem_stepLatticePaths {d : ℕ} {m : Fin d → ℕ} {i j : Fin d}
    (hij : i ≠ j) {w : List (Fin d)} (hw : w ∈ boxLatticePaths m) :
    ((w.filter fun x ↦ decide (x = i ∨ x = j)).map (stdBasisStep d)) ∈ stepLatticePaths 0
        ((m i : ℤ) • stdBasisStep d i + (m j : ℤ) • stdBasisStep d j)
        {stdBasisStep d i, stdBasisStep d j} (m i + m j) := by
  rw [mem_boxLatticePaths] at hw
  suffices ∀ u : List (Fin d),
      ((u.filter fun x ↦ decide (x = i ∨ x = j)).length = u.count i + u.count j) ∧
      (∀ s ∈ (u.filter fun x ↦ decide (x = i ∨ x = j)).map (stdBasisStep d),
        s ∈ ({stdBasisStep d i, stdBasisStep d j} : Set (Fin d → ℤ))) ∧
      ((u.filter fun x ↦ decide (x = i ∨ x = j)).map (stdBasisStep d)).sum =
        (u.count i : ℤ) • stdBasisStep d i + (u.count j : ℤ) • stdBasisStep d j by
    obtain ⟨hlen, hmem, hsum⟩ := this w
    rw [mem_stepLatticePaths, List.length_map, zero_add, hlen, hsum, hw i, hw j]
    exact ⟨rfl, hmem, rfl⟩
  intro u; induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨hlen, hmem, hsum⟩ := ih
    by_cases hxi : x = i
    · subst hxi
      simp only [true_or, decide_true, List.filter_cons_of_pos, List.length_cons, List.map_cons,
        List.sum_cons, List.count_cons_self, List.count_cons_of_ne hij, hlen, hsum, Nat.cast_add,
        Nat.cast_one]
      exact ⟨by omega, fun s hs ↦ (List.mem_cons.mp hs).elim Or.inl (hmem s), by module⟩
    · by_cases hxj : x = j
      · subst hxj
        simp only [or_true, decide_true, List.filter_cons_of_pos, List.length_cons, List.map_cons,
          List.sum_cons, List.count_cons_self, List.count_cons_of_ne hxi, hlen, hsum, Nat.cast_add,
          Nat.cast_one]
        exact ⟨by omega, fun s hs ↦ (List.mem_cons.mp hs).elim Or.inr (hmem s), by module⟩
      · have hnot : ¬ (x = i ∨ x = j) := by tauto
        simp only [hnot, decide_false, Bool.false_eq_true, not_false_eq_true,
          List.filter_cons_of_neg, List.count_cons_of_ne hxi, List.count_cons_of_ne hxj]
        exact ⟨hlen, hmem, hsum⟩
/-- The Ferrers integer partition sequence $\pi_{a,b}(w)$: for each occurrence of `b` in `w` from
left to right, records the number of occurrences of `a` strictly preceding it. -/
@[expose] def ferrersSeq {d : ℕ} (a b : Fin d) : List (Fin d) → List ℕ
  | [] => []
  | x :: w =>
    let rest := if x = a then (ferrersSeq a b w).map (1 + ·) else ferrersSeq a b w
    if x = b then 0 :: rest else rest
theorem ferrersSeq_def {d : ℕ} (a b : Fin d) (w : List (Fin d)) : ferrersSeq a b w = match w with
      | [] => []
      | x :: u =>
        let rest := if x = a then (ferrersSeq a b u).map (1 + ·) else ferrersSeq a b u
        if x = b then 0 :: rest else rest := by cases w <;> rfl
@[simp, grind =] theorem ferrersSeq_nil {d : ℕ} (a b : Fin d) : ferrersSeq a b [] = [] := rfl
theorem ferrersSeq_cons {d : ℕ} (a b x : Fin d) (w : List (Fin d)) : ferrersSeq a b (x :: w) =
      let rest := if x = a then (ferrersSeq a b w).map (1 + ·) else ferrersSeq a b w
      if x = b then 0 :: rest else rest := rfl
theorem ferrersSeq_append {d : ℕ} (a b : Fin d) (w₁ w₂ : List (Fin d)) :
    ferrersSeq a b (w₁ ++ w₂) = ferrersSeq a b w₁ ++ (ferrersSeq a b w₂).map (w₁.count a + ·) := by
  induction w₁ with
  | nil => simp
  | cons x w₁ ih =>
    rw [List.cons_append, ferrersSeq_cons, ferrersSeq_cons]; dsimp only; rw [ih]
    by_cases hxa : x = a
    · subst hxa
      rw [ite_eq_left rfl, ite_eq_left rfl, List.count_cons_self, List.map_append, List.map_map]
      have hfn : ((1 + ·) ∘ (w₁.count x + ·)) = (w₁.count x + 1 + ·) := by funext z; simp; omega
      rw [hfn]; split_ifs <;> rfl
    · rw [ite_eq_right hxa, ite_eq_right hxa, List.count_cons_of_ne hxa]; split_ifs <;> rfl
@[simp, grind =] theorem length_ferrersSeq {d : ℕ} (a b : Fin d) (w : List (Fin d)) :
    (ferrersSeq a b w).length = w.count b := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [ferrersSeq_cons]; dsimp only
    have hlen : (if x = a then (ferrersSeq a b w).map (1 + ·) else ferrersSeq a b w).length =
        w.count b := by split_ifs <;> simp [ih]
    by_cases hxb : x = b
    · subst hxb; simp [hlen]
    · rw [ite_eq_right hxb, List.count_cons_of_ne hxb, hlen]
theorem le_count_of_mem_ferrersSeq {d : ℕ} {a b : Fin d} {w : List (Fin d)} {r : ℕ}
    (hr : r ∈ ferrersSeq a b w) : r ≤ w.count a := by
  induction w generalizing r with
  | nil => simp at hr
  | cons x w ih =>
    rw [ferrersSeq_cons] at hr; dsimp only at hr
    have hrest : ∀ z ∈ (if x = a then (ferrersSeq a b w).map (1 + ·) else ferrersSeq a b w),
        z ≤ (x :: w).count a := fun z hz ↦ by
      by_cases hxa : x = a
      · subst hxa; rw [ite_eq_left rfl, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz; have := ih hy; simp; omega
      · rw [ite_eq_right hxa] at hz; rw [List.count_cons_of_ne hxa]; exact ih hz
    by_cases hxb : x = b
    · rw [ite_eq_left hxb] at hr
      exact (List.mem_cons.mp hr).elim (fun h ↦ by omega) (hrest r)
    · rw [ite_eq_right hxb] at hr; exact hrest r hr
theorem pairwise_le_ferrersSeq {d : ℕ} (a b : Fin d) (w : List (Fin d)) :
    List.Pairwise (· ≤ ·) (ferrersSeq a b w) := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons x w ih =>
    rw [ferrersSeq_cons]; dsimp only
    have hrest : List.Pairwise (· ≤ ·)
        (if x = a then (ferrersSeq a b w).map (1 + ·) else ferrersSeq a b w) := by
      split_ifs; exacts [ih.map (1 + ·) fun _ _ h ↦ by omega, ih]
    by_cases hxb : x = b
    · rw [ite_eq_left hxb]; exact List.pairwise_cons.mpr ⟨fun _ _ ↦ Nat.zero_le _, hrest⟩
    · rw [ite_eq_right hxb]; exact hrest
theorem getD_ferrersSeq_mono {d : ℕ} {a b : Fin d} {w : List (Fin d)} {i j : ℕ}
    (hij : i ≤ j) (hj : j < w.count b) :
    (ferrersSeq a b w).getD i 0 ≤ (ferrersSeq a b w).getD j 0 := by
  have hlen := length_ferrersSeq a b w
  have hi' : i < (ferrersSeq a b w).length := by omega
  have hj' : j < (ferrersSeq a b w).length := by omega
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; rfl)
    (List.pairwise_iff_getElem.mp (pairwise_le_ferrersSeq a b w) i j hi' hj')
theorem ferrersSeq_eq_faceProjection {d : ℕ} {a b : Fin d} (hab : a ≠ b) (w : List (Fin d)) :
    ferrersSeq a b w = ferrersSeq 0 1 (faceProjection a b w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [ferrersSeq_cons, faceProjection_cons]; by_cases hxa : x = a
    · subst hxa; simp [hab, ferrersSeq_cons, ih, (by decide : (0 : Fin 2) ≠ 1)]
    · rw [ite_eq_right hxa]; by_cases hxb : x = b
      · subst hxb; simp [hxa, ferrersSeq_cons, ih, (by decide : (1 : Fin 2) ≠ 0)]
      · simp [hxa, hxb, ih]
private theorem sum_map_one_add (l : List ℕ) : (l.map (1 + ·)).sum = l.length + l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
/-- Ferrers diagram complementarity: for `a ≠ b`,
`(ferrersSeq a b w).sum + (ferrersSeq b a w).sum = w.count a * w.count b`. -/
theorem sum_ferrersSeq_add_sum_ferrersSeq_swap {d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (w : List (Fin d)) :
    (ferrersSeq a b w).sum + (ferrersSeq b a w).sum = w.count a * w.count b := by
  induction w with
  | nil => simp
  | cons x w ih =>
    by_cases hxa : x = a
    · subst hxa
      simp only [ferrersSeq_cons, ↓reduceIte, ite_eq_right hab, List.sum_cons, zero_add,
        sum_map_one_add, length_ferrersSeq, List.count_cons_self, List.count_cons_of_ne hab]
      rw [show w.count b + (ferrersSeq x b w).sum + (ferrersSeq b x w).sum =
        w.count b + ((ferrersSeq x b w).sum + (ferrersSeq b x w).sum) by omega, ih]; ring
    · by_cases hxb : x = b
      · subst hxb
        simp only [ferrersSeq_cons, ↓reduceIte, ite_eq_right hxa, List.sum_cons, zero_add,
          sum_map_one_add, length_ferrersSeq, List.count_cons_self, List.count_cons_of_ne hxa]
        rw [show (ferrersSeq a x w).sum + (w.count a + (ferrersSeq x a w).sum) =
          w.count a + ((ferrersSeq a x w).sum + (ferrersSeq x a w).sum) by omega, ih]; ring
      · simp [ferrersSeq_cons, hxa, hxb, List.count_cons_of_ne hxa, List.count_cons_of_ne hxb, ih]
/-- Two-dimensional Ferrers sequence $\pi(\Pi) = \pi_{0,1}(\Pi)$. -/
abbrev ferrersSeq2D (w : List (Fin 2)) : List ℕ := ferrersSeq 0 1 w
theorem ferrersSeq2D_def (w : List (Fin 2)) : ferrersSeq2D w = ferrersSeq 0 1 w := rfl
/-- Complementary two-dimensional Ferrers sequence $\pi_{1,0}(\Pi)$. -/
abbrev ferrersCompl2D (w : List (Fin 2)) : List ℕ := ferrersSeq 1 0 w
theorem ferrersCompl2D_def (w : List (Fin 2)) : ferrersCompl2D w = ferrersSeq 1 0 w := rfl
/-- Part-multiplicity sequence $\pi^\star = (\pi^\star(0), \dots, \pi^\star(\text{bound}))$. -/
@[expose] def partMult (bound : ℕ) (π : List ℕ) : List ℕ :=
  (List.range (bound + 1)).map fun r ↦ π.count r
theorem partMult_def (bound : ℕ) (π : List ℕ) :
    partMult bound π = (List.range (bound + 1)).map fun r ↦ π.count r := rfl
@[simp, grind =] theorem length_partMult (bound : ℕ) (π : List ℕ) :
    (partMult bound π).length = bound + 1 := by simp [partMult_def]
@[grind =] theorem getD_partMult {bound : ℕ} (π : List ℕ) {r : ℕ} (hr : r ≤ bound) :
    (partMult bound π).getD r 0 = π.count r := by
  have hlt : r < (partMult bound π).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlt]; simp [partMult_def]
private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
private theorem sum_range_mul_count_eq_sum_map {M : ℕ} (f : ℕ → ℕ) {π : List ℕ}
    (hπ : ∀ x ∈ π, x ≤ M) : ∑ r ∈ Finset.range (M + 1), f r * π.count r = (π.map f).sum := by
  induction π with
  | nil => simp
  | cons x π ih =>
    have hx : x ∈ Finset.range (M + 1) := by have := hπ x List.mem_cons_self; simp; omega
    have hcnt : ∀ r, f r * (x :: π).count r = f r * π.count r + if r = x then f r else 0 :=
      fun r ↦ by
        by_cases hrx : r = x; · subst hrx; simp [Nat.mul_add]
        rw [ite_eq_right hrx, add_zero, List.count_cons_of_ne (Ne.symm hrx)]
    simp_rw [hcnt, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' (Finset.range (M + 1)) x f, ite_eq_left hx,
      ih fun y hy ↦ hπ y (List.mem_cons_of_mem _ hy), List.map_cons, List.sum_cons, add_comm]
theorem sum_partMult_of_le {bound : ℕ} {π : List ℕ} (hπ : ∀ x ∈ π, x ≤ bound) :
    (partMult bound π).sum = π.length := by
  rw [partMult_def, sum_map_range]; have h := sum_range_mul_count_eq_sum_map (fun _ ↦ 1) hπ
  simpa only [one_mul, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using h
/-- Coordinatewise dot product $\sum_r u_r v_r$ of two natural-number sequences. -/
@[expose] def seqDot (u v : List ℕ) : ℕ := (List.zipWith (· * ·) u v).sum
theorem seqDot_def (u v : List ℕ) : seqDot u v = (List.zipWith (· * ·) u v).sum := rfl
@[simp, grind =] theorem seqDot_nil_left (v : List ℕ) : seqDot [] v = 0 := rfl
@[simp, grind =] theorem seqDot_nil_right (u : List ℕ) : seqDot u [] = 0 := by simp [seqDot_def]
@[simp, grind =] theorem seqDot_cons_cons (a b : ℕ) (u v : List ℕ) :
    seqDot (a :: u) (b :: v) = a * b + seqDot u v := by simp [seqDot_def]
theorem seqDot_comm (u v : List ℕ) : seqDot u v = seqDot v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih => cases v with | nil => simp | cons b v => simp [ih v, mul_comm]
private theorem seqDot_eq_sum_range_len : ∀ {L : ℕ} {u v : List ℕ}, u.length = L → v.length = L →
      seqDot u v = ∑ r ∈ Finset.range L, u.getD r 0 * v.getD r 0
  | 0, u, _, hu, _ => by cases u <;> simp at hu ⊢
  | L + 1, [], _, hu, _ => by simp at hu
  | L + 1, _ :: _, [], _, hv => by simp at hv
  | L + 1, a :: u, b :: v, hu, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
    rw [seqDot_cons_cons, Finset.sum_range_succ', add_comm (∑ _ ∈ _, _)]
    exact congrArg (a * b + ·) (seqDot_eq_sum_range_len hu hv)
theorem seqDot_eq_sum_range_of_length {u v : List ℕ} {N : ℕ}
    (hu : u.length = N + 1) (hv : v.length = N + 1) :
    seqDot u v = ∑ r ∈ Finset.range (N + 1), u.getD r 0 * v.getD r 0 :=
  seqDot_eq_sum_range_len hu hv
theorem seqDot_range_partMult {M : ℕ} {π : List ℕ} (hπ : ∀ x ∈ π, x ≤ M) :
    seqDot (List.range (M + 1)) (partMult M π) = π.sum := by
  rw [seqDot_eq_sum_range_of_length (by simp) (length_partMult M π)]
  have hcongr : ∑ r ∈ Finset.range (M + 1),
      (List.range (M + 1)).getD r 0 * (partMult M π).getD r 0 =
      ∑ r ∈ Finset.range (M + 1), r * π.count r := Finset.sum_congr rfl fun r hr ↦ by
    have hr' : r ≤ M := by simp at hr; omega
    have hlt : r < (List.range (M + 1)).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_range, getD_partMult π hr']
  rw [hcongr, sum_range_mul_count_eq_sum_map (fun r ↦ r) hπ, List.map_id']
private theorem count_zero_replicate_one_fin2 (k : ℕ) :
    (List.replicate k (1 : Fin 2)).count 0 = 0 := by
  rw [List.count_replicate, ite_eq_right]; decide
private def wordOfMult : ∀ (M : ℕ), (Fin (M + 1) → ℕ) → List (Fin 2)
  | 0, f => List.replicate (f 0) 1
  | M + 1, f => List.replicate (f 0) 1 ++ (0 : Fin 2) :: wordOfMult M (Fin.tail f)
private theorem count_zero_wordOfMult :
    ∀ (M : ℕ) (f : Fin (M + 1) → ℕ), (wordOfMult M f).count 0 = M
  | 0, f => count_zero_replicate_one_fin2 (f 0)
  | M + 1, f => by
    simp [wordOfMult, count_zero_replicate_one_fin2, count_zero_wordOfMult M (Fin.tail f)]
private theorem count_one_wordOfMult :
    ∀ (M : ℕ) (f : Fin (M + 1) → ℕ), (wordOfMult M f).count 1 = ∑ r : Fin (M + 1), f r
  | 0, f => by simp [wordOfMult]
  | M + 1, f => by
    simp only [wordOfMult, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      List.count_cons_of_ne (by decide : (0 : Fin 2) ≠ 1), count_one_wordOfMult M (Fin.tail f)]
    rw [Fin.sum_univ_succ (f := f)]; rfl
private theorem ferrersSeq_eq_replicate_zero_of_count_eq_zero {d : ℕ} {a b : Fin d}
    {u : List (Fin d)} (hu : u.count a = 0) :
    ferrersSeq a b u = List.replicate (u.count b) 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hxa : x ≠ a := fun h ↦ by subst h; simp at hu
    rw [List.count_cons_of_ne hxa] at hu; rw [ferrersSeq_cons]; simp only [hxa, ↓reduceIte, ih hu]
    by_cases hxb : x = b
    · subst hxb; simp [List.replicate_succ]
    · simp [hxb, List.count_cons_of_ne hxb]
private theorem ferrersSeq_replicate_right {d : ℕ} {a b : Fin d} (hab : a ≠ b) (k : ℕ) :
    ferrersSeq a b (List.replicate k b) = List.replicate k 0 := by
  have hc : (List.replicate k b).count a = 0 := by
    rw [List.count_replicate, ite_eq_right]; exact beq_false_of_ne hab.symm |> fun h ↦ by simp [h]
  rw [ferrersSeq_eq_replicate_zero_of_count_eq_zero hc, List.count_replicate_self]
private theorem ferrersSeq2D_replicate_append_cons (k : ℕ) (u : List (Fin 2)) :
    ferrersSeq2D (List.replicate k 1 ++ 0 :: u) =
      List.replicate k 0 ++ (ferrersSeq2D u).map (1 + ·) := by
  change ferrersSeq 0 1 (List.replicate k 1 ++ 0 :: u) = _
  rw [ferrersSeq_append, ferrersSeq_replicate_right (by decide : (0 : Fin 2) ≠ 1),
    count_zero_replicate_one_fin2]
  simp [ferrersSeq_cons, (by decide : (0 : Fin 2) ≠ 1)]
private theorem count_zero_map_one_add (xs : List ℕ) : (xs.map (1 + ·)).count 0 = 0 := by
  rw [List.count_eq_zero, List.mem_map]; rintro ⟨_, _, hz⟩; omega
private theorem count_succ_map_one_add (xs : List ℕ) (r : ℕ) :
    (xs.map (1 + ·)).count (r + 1) = xs.count r := by
  have hinj : Function.Injective (1 + · : ℕ → ℕ) := fun x y (h : 1 + x = 1 + y) ↦ by omega
  rw [show r + 1 = 1 + r by omega, List.count_map_of_injective _ _ hinj]
private theorem count_replicate_zero_append_map_succ (k : ℕ) (xs : List ℕ) (r : ℕ) :
    (List.replicate k 0 ++ xs.map (1 + ·)).count (r + 1) = xs.count r := by
  rw [List.count_append, List.count_replicate, count_succ_map_one_add]
  have hne : ¬ ((0 == r + 1) = true) := by simp
  simp [hne]
private theorem count_ferrersSeq2D_wordOfMult : ∀ (M : ℕ) (f : Fin (M + 1) → ℕ) (r : Fin (M + 1)),
      (ferrersSeq2D (wordOfMult M f)).count r.1 = f r
  | 0, f, r => by
    rcases Fin.eq_zero r with rfl
    simp [wordOfMult, ferrersSeq_replicate_right (by decide : (0 : Fin 2) ≠ 1)]
  | M + 1, f, r => by
    rw [wordOfMult, ferrersSeq2D_replicate_append_cons]
    refine Fin.cases (by simp [List.count_append, count_zero_map_one_add]) (fun i ↦ ?_) r
    rw [Fin.val_succ, count_replicate_zero_append_map_succ,
      count_ferrersSeq2D_wordOfMult M (Fin.tail f) i]; rfl
private theorem eq_replicate_one_of_count_zero_eq_zero {w : List (Fin 2)} (hw : w.count 0 = 0) :
    w = List.replicate (w.count 1) 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    fin_cases x
    · simp at hw
    · simp only [Fin.mk_one, List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hw
      rw [Fin.mk_one, List.count_cons_self, List.replicate_succ, ← ih hw]
private theorem split_first_zero_fin2 :
    ∀ {w : List (Fin 2)}, 0 < w.count 0 → ∃ (k : ℕ) (u : List (Fin 2)),
      w = List.replicate k 1 ++ 0 :: u
  | [], h => by simp at h
  | x :: w, h => by
    fin_cases x
    · exact ⟨0, w, rfl⟩
    · simp only [Fin.mk_one, List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
      obtain ⟨k, u, rfl⟩ := split_first_zero_fin2 h; exact ⟨k + 1, u, by simp [List.replicate_succ]⟩
private theorem wordOfMult_count_ferrersSeq2D : ∀ (M : ℕ) {w : List (Fin 2)}, w.count 0 = M →
      wordOfMult M (fun r ↦ (ferrersSeq2D w).count r.1) = w
  | 0, w, hw => by
    rw [eq_replicate_one_of_count_zero_eq_zero hw]
    simp [wordOfMult, ferrersSeq_replicate_right (by decide : (0 : Fin 2) ≠ 1)]
  | M + 1, w, hw => by
    obtain ⟨k, u, rfl⟩ := split_first_zero_fin2 (by omega : 0 < w.count 0)
    have hu : u.count 0 = M := by
      simp only [List.count_append, count_zero_replicate_one_fin2, zero_add,
        List.count_cons_self] at hw; omega
    have hseq := ferrersSeq2D_replicate_append_cons k u
    have hf0 : (ferrersSeq2D (List.replicate k 1 ++ 0 :: u)).count 0 = k := by
      rw [hseq, List.count_append, count_zero_map_one_add]; simp
    have htail : Fin.tail (fun r : Fin (M + 2) ↦
        (ferrersSeq2D (List.replicate k 1 ++ 0 :: u)).count r.1) =
        fun i : Fin (M + 1) ↦ (ferrersSeq2D u).count i.1 := funext fun i ↦ by
      simp only [Fin.tail, Fin.val_succ, hseq, count_replicate_zero_append_map_succ]
    rw [wordOfMult, Fin.val_zero, hf0, htail, wordOfMult_count_ferrersSeq2D M hu]
/-- Bijection between `w ∈ boxLatticePaths ![M, N]` and multiplicity vectors
`{f : Fin (M + 1) → ℕ // ∑ r, f r = N}` via `r ↦ (ferrersSeq2D w).count r.1`. -/
def boxLatticePathsTwoEquivMult (M N : ℕ) : {w // w ∈ boxLatticePaths ![M, N]} ≃
      {f : Fin (M + 1) → ℕ // ∑ r : Fin (M + 1), f r = N} where
  toFun w := ⟨fun r ↦ (ferrersSeq2D w.1).count r.1, by
    have hw0 : w.1.count 0 = M := by simpa using (mem_boxLatticePaths.mp w.2) 0
    have hw1 : w.1.count 1 = N := by simpa using (mem_boxLatticePaths.mp w.2) 1
    have hsum : ∑ r : Fin (M + 1), (ferrersSeq2D w.1).count r.1 =
        (partMult M (ferrersSeq2D w.1)).sum := by
      rw [partMult_def, sum_map_range,
        Fin.sum_univ_eq_sum_range (fun r ↦ (ferrersSeq2D w.1).count r)]
    rw [hsum, sum_partMult_of_le (fun x hx ↦ (le_count_of_mem_ferrersSeq hx).trans hw0.le),
      length_ferrersSeq, hw1]⟩
  invFun f := ⟨wordOfMult M f.1, mem_boxLatticePaths.mpr fun k ↦ by
    fin_cases k
    · simp [count_zero_wordOfMult]
    · simp [count_one_wordOfMult, f.2]⟩
  left_inv w :=
    Subtype.ext (wordOfMult_count_ferrersSeq2D M (by simpa using (mem_boxLatticePaths.mp w.2) 0))
  right_inv f := Subtype.ext (funext (count_ferrersSeq2D_wordOfMult M f.1))

/-! ### 3. Prefix Projection, Hypervolume Under Path, and Restricted Partition Sequences -/
/-- Prefix projection onto the initial $d$ coordinates, dropping `Fin.last d`. -/
@[expose] def initProjection {d : ℕ} (w : List (Fin (d + 1))) : List (Fin d) :=
  w.filterMap fun x ↦ if h : x.1 < d then some ⟨x.1, h⟩ else none
theorem initProjection_def {d : ℕ} (w : List (Fin (d + 1))) :
    initProjection w = w.filterMap fun x ↦ if h : x.1 < d then some ⟨x.1, h⟩ else none := rfl
@[simp, grind =] theorem initProjection_nil {d : ℕ} :
    initProjection ([] : List (Fin (d + 1))) = [] := rfl
@[simp, grind =] theorem initProjection_cons_castSucc {d : ℕ} (i : Fin d)
    (w : List (Fin (d + 1))) : initProjection (i.castSucc :: w) = i :: initProjection w := by
  simp [initProjection_def, Fin.val_castSucc, i.isLt]
@[simp, grind =] theorem initProjection_cons_last {d : ℕ} (w : List (Fin (d + 1))) :
    initProjection (Fin.last d :: w) = initProjection w := by simp [initProjection_def]
@[simp, grind =] theorem initProjection_append {d : ℕ} (w₁ w₂ : List (Fin (d + 1))) :
    initProjection (w₁ ++ w₂) = initProjection w₁ ++ initProjection w₂ := by
  simp [initProjection_def]
@[simp, grind =] theorem count_initProjection {d : ℕ} (w : List (Fin (d + 1))) (i : Fin d) :
    (initProjection w).count i = w.count i.castSucc := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · rw [initProjection_cons_last, List.count_cons_of_ne (Fin.castSucc_ne_last i).symm, ih]
    · rw [initProjection_cons_castSucc]
      by_cases hji : j = i
      · subst hji; simp [ih]
      · rw [List.count_cons_of_ne hji, List.count_cons_of_ne (Fin.castSucc_inj.not.mpr hji), ih]
theorem initProjection_mem_boxLatticePaths {d : ℕ} {m : Fin (d + 1) → ℕ}
    {w : List (Fin (d + 1))} (hw : w ∈ boxLatticePaths m) :
    initProjection w ∈ boxLatticePaths (Fin.init m) := by
  rw [mem_boxLatticePaths] at hw ⊢; intro i; simp [Fin.init, hw i.castSucc]
@[simp, grind =] theorem ferrersSeq_initProjection {d : ℕ} (i j : Fin d) (w : List (Fin (d + 1))) :
    ferrersSeq i j (initProjection w) = ferrersSeq i.castSucc j.castSucc w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    refine Fin.lastCases ?_ (fun k ↦ ?_) x
    · rw [initProjection_cons_last, ferrersSeq_cons]
      simp [(Fin.castSucc_ne_last i).symm, (Fin.castSucc_ne_last j).symm, ih]
    · rw [initProjection_cons_castSucc, ferrersSeq_cons, ferrersSeq_cons]
      simp [Fin.castSucc_inj, ih]
/-- Closed Euclidean unit cell $[x_0, x_0 + 1] \times \dots \times [x_{d-1}, x_{d-1} + 1]$. -/
@[expose] def unitCell {d : ℕ} (x : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {p | ∀ i : Fin d, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1}
theorem unitCell_def {d : ℕ} (x : Fin d → ℕ) :
    unitCell x = {p | ∀ i : Fin d, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1} := rfl
@[simp, grind =] theorem mem_unitCell {d : ℕ} {x : Fin d → ℕ} {p : Fin d → ℝ} :
    p ∈ unitCell x ↔ ∀ i : Fin d, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1 := Iff.rfl
/-- Closed two-dimensional $(u, v)$-face $[x_u, x_u + 1] \times [x_v, x_v + 1]$ of `unitCell x`. -/
@[expose] def unitCellFace {d : ℕ} (u v : Fin d) (x : Fin d → ℕ) : Set (ℝ × ℝ) :=
  {q | (x u : ℝ) ≤ q.1 ∧ q.1 ≤ (x u : ℝ) + 1 ∧ (x v : ℝ) ≤ q.2 ∧ q.2 ≤ (x v : ℝ) + 1}
theorem unitCellFace_def {d : ℕ} (u v : Fin d) (x : Fin d → ℕ) : unitCellFace u v x =
      {q | (x u : ℝ) ≤ q.1 ∧ q.1 ≤ (x u : ℝ) + 1 ∧ (x v : ℝ) ≤ q.2 ∧ q.2 ≤ (x v : ℝ) + 1} := rfl
@[simp, grind =] theorem mem_unitCellFace {d : ℕ} {u v : Fin d} {x : Fin d → ℕ} {q : ℝ × ℝ} :
    q ∈ unitCellFace u v x ↔
      (x u : ℝ) ≤ q.1 ∧ q.1 ≤ (x u : ℝ) + 1 ∧ (x v : ℝ) ≤ q.2 ∧ q.2 ≤ (x v : ℝ) + 1 := Iff.rfl
/-- Finite set of lattice cells $x \in \prod_i [0, m_i)$ beneath `w`. -/
@[expose] def cellsUnderPath {d : ℕ} (m : Fin d → ℕ) (w : List (Fin d)) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.range (m i)).filter fun x ↦
    ∀ u v : Fin d, u < v → x u < (ferrersSeq u v w).getD (x v) 0
theorem cellsUnderPath_def {d : ℕ} (m : Fin d → ℕ) (w : List (Fin d)) :
    cellsUnderPath m w = (Fintype.piFinset fun i : Fin d ↦ Finset.range (m i)).filter fun x ↦
        ∀ u v : Fin d, u < v → x u < (ferrersSeq u v w).getD (x v) 0 := rfl
@[simp, grind =] theorem mem_cellsUnderPath {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)}
    {x : Fin d → ℕ} :
    x ∈ cellsUnderPath m w ↔ (∀ i : Fin d, x i < m i) ∧
        ∀ u v : Fin d, u < v → x u < (ferrersSeq u v w).getD (x v) 0 := by
  simp [cellsUnderPath_def]
/-- Discrete $d$-dimensional hypervolume enclosed beneath `w` in the box determined by `m`. -/
@[expose] def pathVolume {d : ℕ} (m : Fin d → ℕ) (w : List (Fin d)) : ℕ :=
  (cellsUnderPath m w).card
theorem pathVolume_def {d : ℕ} (m : Fin d → ℕ) (w : List (Fin d)) :
    pathVolume m w = (cellsUnderPath m w).card := rfl
/-- Reflecting $y_1 \mapsto m_1 - 1 - y_1$ turns `cellsUnderPath m w` in dimension $2$ into a
downward-closed Ferrers lower set in $\mathbb{N}^2$. -/
theorem isLowerSet_cellsUnderPath_two_reflect {m : Fin 2 → ℕ} {w : List (Fin 2)}
    (hw : w ∈ boxLatticePaths m) :
    IsLowerSet {y : Fin 2 → ℕ |
      y 0 < m 0 ∧ y 1 < m 1 ∧ ![y 0, m 1 - 1 - y 1] ∈ cellsUnderPath m w} := by
  intro x y hyx ⟨hx0, hx1, hxmem⟩; rw [mem_cellsUnderPath] at hxmem
  have hy0 : y 0 < m 0 := lt_of_le_of_lt (hyx 0) hx0
  have hy1 : y 1 < m 1 := lt_of_le_of_lt (hyx 1) hx1; have hyx1 : y 1 ≤ x 1 := hyx 1
  refine ⟨hy0, hy1, mem_cellsUnderPath.mpr ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · fin_cases i; exacts [hy0, by simp; omega]
  · fin_cases u <;> fin_cases v
    · simp at huv
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hx01 := hxmem.2 0 1 (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx01
      have hw1 : w.count 1 = m 1 := (mem_boxLatticePaths.mp hw) 1
      have hle_idx : m 1 - 1 - x 1 ≤ m 1 - 1 - y 1 := by omega
      have hlt_idx : m 1 - 1 - y 1 < w.count 1 := by rw [hw1]; omega
      exact lt_of_le_of_lt (hyx 0) (lt_of_lt_of_le hx01 (getD_ferrersSeq_mono hle_idx hlt_idx))
    · simp at huv
    · simp at huv
/-- Without reversing the second coordinate, `cellsUnderPath ![2, 2] [1, 0, 0, 1]` is not a lower
set in $\mathbb{N}^2$. -/
theorem not_isLowerSet_cellsUnderPath_witness :
    ¬ IsLowerSet (cellsUnderPath ![2, 2] ([1, 0, 0, 1] : List (Fin 2)) : Set (Fin 2 → ℕ)) := by
  intro hlow
  have hmem : (![0, 1] : Fin 2 → ℕ) ∈ cellsUnderPath ![2, 2] ([1, 0, 0, 1] : List (Fin 2)) := by
    decide
  have hle : (![0, 0] : Fin 2 → ℕ) ≤ ![0, 1] := fun i ↦ by fin_cases i <;> decide
  exact (by decide : (![0, 0] : Fin 2 → ℕ) ∉
    cellsUnderPath ![2, 2] ([1, 0, 0, 1] : List (Fin 2))) (hlow hle hmem)
/-- Zero-based index in `w` of the `n`-th occurrence (zero-indexed) of `a`. -/
@[expose] def nthOccurrence {α : Type*} [DecidableEq α] (a : α) : List α → ℕ → ℕ
  | [], _ => 0
  | x :: w, 0 => if x = a then 0 else nthOccurrence a w 0 + 1
  | x :: w, n + 1 => (if x = a then nthOccurrence a w n else nthOccurrence a w (n + 1)) + 1
theorem nthOccurrence_def {α : Type*} [DecidableEq α] (a : α) (w : List α) (n : ℕ) :
    nthOccurrence a w n =
      match w, n with
      | [], _ => 0
      | x :: u, 0 => if x = a then 0 else nthOccurrence a u 0 + 1
      | x :: u, k + 1 =>
        (if x = a then nthOccurrence a u k else nthOccurrence a u (k + 1)) + 1 := by
  cases w <;> cases n <;> rfl
@[simp, grind =] theorem nthOccurrence_nil {α : Type*} [DecidableEq α] (a : α) (n : ℕ) :
    nthOccurrence a [] n = 0 := rfl
theorem nthOccurrence_lt_length {α : Type*} [DecidableEq α] {a : α} {w : List α} {n : ℕ}
    (hn : n < w.count a) : nthOccurrence a w n < w.length := by
  induction w generalizing n with
  | nil => simp at hn
  | cons x w ih =>
    cases n <;> simp only [nthOccurrence, List.length_cons] <;> split_ifs with hxa
    · omega
    · rw [List.count_cons_of_ne hxa] at hn; exact Nat.add_lt_add_right (ih hn) 1
    · subst hxa; simp only [List.count_cons_self] at hn
      exact Nat.add_lt_add_right (ih (Nat.lt_of_succ_lt_succ hn)) 1
    · rw [List.count_cons_of_ne hxa] at hn; exact Nat.add_lt_add_right (ih hn) 1
@[simp, grind =] theorem getElem_nthOccurrence {α : Type*} [DecidableEq α] {a : α} {w : List α}
    {n : ℕ} (hn : n < w.count a) : w[nthOccurrence a w n]'(nthOccurrence_lt_length hn) = a := by
  induction w generalizing n with
  | nil => simp at hn
  | cons x w ih =>
    cases n <;> by_cases hxa : x = a
    · subst hxa; simp [nthOccurrence]
    · rw [List.count_cons_of_ne hxa] at hn; simp [nthOccurrence, hxa, ih hn]
    · subst hxa; simp only [List.count_cons_self] at hn
      simp [nthOccurrence, ih (Nat.lt_of_succ_lt_succ hn)]
    · rw [List.count_cons_of_ne hxa] at hn; simp [nthOccurrence, hxa, ih hn]
@[simp, grind =] theorem count_take_nthOccurrence {α : Type*} [DecidableEq α] {a : α} {w : List α}
    {n : ℕ} (hn : n < w.count a) : (w.take (nthOccurrence a w n)).count a = n := by
  induction w generalizing n with
  | nil => simp at hn
  | cons x w ih =>
    cases n <;> by_cases hxa : x = a
    · subst hxa; simp [nthOccurrence]
    · rw [List.count_cons_of_ne hxa] at hn
      simp [nthOccurrence, hxa, List.count_cons_of_ne hxa, ih hn]
    · subst hxa; simp only [List.count_cons_self] at hn
      simp [nthOccurrence, ih (Nat.lt_of_succ_lt_succ hn)]
    · rw [List.count_cons_of_ne hxa] at hn
      simp [nthOccurrence, hxa, List.count_cons_of_ne hxa, ih hn]
private theorem nthOccurrence_cons_of_ne {α : Type*} [DecidableEq α] {a x : α} (hxa : x ≠ a)
    (w : List α) (n : ℕ) : nthOccurrence a (x :: w) n = nthOccurrence a w n + 1 := by
  cases n <;> simp [nthOccurrence, hxa]
/-- For `n < w.count a` and `k < w.count b`,
`n < (ferrersSeq a b w).getD k 0 ↔ nthOccurrence a w n < nthOccurrence b w k`. -/
theorem lt_getD_ferrersSeq_iff_nthOccurrence_lt {d : ℕ} {a b : Fin d} {w : List (Fin d)}
    {n k : ℕ} (hn : n < w.count a) (hk : k < w.count b) :
    n < (ferrersSeq a b w).getD k 0 ↔ nthOccurrence a w n < nthOccurrence b w k := by
  induction w generalizing n k with
  | nil => simp at hn
  | cons x w ih =>
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · subst hxa; have hab : x = b := hxb; subst hab; simp only [List.count_cons_self] at hn hk
      cases k with
      | zero => simp [ferrersSeq_cons, nthOccurrence]
      | succ k =>
        have hk' : k < (ferrersSeq x x w).length := by rw [length_ferrersSeq]; omega
        have hk_m : k < ((ferrersSeq x x w).map (1 + ·)).length :=
          (List.length_map (1 + ·)).symm ▸ hk'
        cases n with
        | zero =>
          simp only [ferrersSeq_cons, ↓reduceIte, nthOccurrence]
          rw [show (0 :: List.map (1 + ·) (ferrersSeq x x w)).getD (k + 1) 0 =
              (List.map (1 + ·) (ferrersSeq x x w)).getD k 0 from rfl,
            List.getD_eq_getElem _ _ hk_m, List.getElem_map]; omega
        | succ n =>
          simp only [ferrersSeq_cons, ↓reduceIte, nthOccurrence]
          rw [show (0 :: List.map (1 + ·) (ferrersSeq x x w)).getD (k + 1) 0 =
              (List.map (1 + ·) (ferrersSeq x x w)).getD k 0 from rfl,
            List.getD_eq_getElem _ _ hk_m, List.getElem_map, ← List.getD_eq_getElem _ 0 hk']
          have := ih (Nat.lt_of_succ_lt_succ hn) (Nat.lt_of_succ_lt_succ hk); omega
    · subst hxa; simp only [List.count_cons_self] at hn; rw [List.count_cons_of_ne hxb] at hk
      have hk' : k < (ferrersSeq x b w).length := by rw [length_ferrersSeq]; exact hk
      have hk_m : k < ((ferrersSeq x b w).map (1 + ·)).length :=
        (List.length_map (1 + ·)).symm ▸ hk'
      rw [nthOccurrence_cons_of_ne hxb]
      cases n with
      | zero =>
        simp only [ferrersSeq_cons, ↓reduceIte, ite_eq_right hxb, nthOccurrence]
        rw [List.getD_eq_getElem _ _ hk_m, List.getElem_map]; omega
      | succ n =>
        simp only [ferrersSeq_cons, ↓reduceIte, ite_eq_right hxb, nthOccurrence]
        rw [List.getD_eq_getElem _ _ hk_m, List.getElem_map, ← List.getD_eq_getElem _ 0 hk']
        have := ih (Nat.lt_of_succ_lt_succ hn) hk; omega
    · subst hxb; rw [List.count_cons_of_ne hxa] at hn; simp only [List.count_cons_self] at hk
      cases k with
      | zero => cases n <;> simp [ferrersSeq_cons, hxa, nthOccurrence]
      | succ k =>
        rw [nthOccurrence_cons_of_ne hxa]
        simp only [ferrersSeq_cons, ite_eq_right hxa, ↓reduceIte, nthOccurrence]
        rw [show (0 :: ferrersSeq a x w).getD (k + 1) 0 = (ferrersSeq a x w).getD k 0 from rfl]
        have := ih hn (Nat.lt_of_succ_lt_succ hk); omega
    · rw [List.count_cons_of_ne hxa] at hn; rw [List.count_cons_of_ne hxb] at hk
      rw [nthOccurrence_cons_of_ne hxa, nthOccurrence_cons_of_ne hxb, ferrersSeq_cons,
        ite_eq_right hxa, ite_eq_right hxb]
      have := ih hn hk; omega
/-- Occurrence-chain characterization of `cellsUnderPath m w` for `w ∈ boxLatticePaths m`. -/
theorem mem_cellsUnderPath_iff_nthOccurrence {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)}
    (hw : w ∈ boxLatticePaths m) {x : Fin d → ℕ} :
    x ∈ cellsUnderPath m w ↔ (∀ i : Fin d, x i < m i) ∧
        ∀ u v : Fin d, u < v → nthOccurrence u w (x u) < nthOccurrence v w (x v) := by
  rw [mem_cellsUnderPath]; have hcnt := mem_boxLatticePaths.mp hw
  refine and_congr_right fun hx ↦ forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  exact lt_getD_ferrersSeq_iff_nthOccurrence_lt (by rw [hcnt u]; exact hx u)
    (by rw [hcnt v]; exact hx v)
private theorem strictMono_fin_iff_adjacent {d : ℕ} (g : Fin d → ℕ) :
    (∀ u v : Fin d, u < v → g u < g v) ↔
      ∀ (u : ℕ) (hu : u + 1 < d), g ⟨u, by omega⟩ < g ⟨u + 1, hu⟩ := by
  refine ⟨fun h u hu ↦ h ⟨u, by omega⟩ ⟨u + 1, hu⟩ (by simp [Fin.lt_def]), fun hadj ↦ ?_⟩
  have hstep : ∀ (u step : ℕ) (hv : u + (step + 1) < d),
      g ⟨u, by omega⟩ < g ⟨u + (step + 1), hv⟩ := fun u step ↦ by
    induction step with
    | zero => exact fun hv ↦ hadj u hv
    | succ step ih => exact fun hv ↦ lt_trans (ih (by omega)) (hadj (u + (step + 1)) (by omega))
  intro u v huv; have hlt : u.1 < v.1 := Fin.lt_def.mp huv
  obtain ⟨step, hstep_eq⟩ := Nat.exists_eq_add_of_lt hlt
  have hv' : u.1 + (step + 1) < d := by have := v.isLt; omega
  have hgoal := hstep u.1 step hv'
  have heq : (⟨u.1 + (step + 1), hv'⟩ : Fin d) = v := Fin.ext (by dsimp; omega); rwa [heq] at hgoal
/-- Adjacent-face characterization of `cellsUnderPath m w` for `w ∈ boxLatticePaths m`. -/
theorem mem_cellsUnderPath_iff_adjacent {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)}
    (hw : w ∈ boxLatticePaths m) {x : Fin d → ℕ} :
    x ∈ cellsUnderPath m w ↔ (∀ i : Fin d, x i < m i) ∧ ∀ (u : ℕ) (hu : u + 1 < d),
          x ⟨u, by omega⟩ < (ferrersSeq ⟨u, by omega⟩ ⟨u + 1, hu⟩ w).getD (x ⟨u + 1, hu⟩) 0 := by
  rw [mem_cellsUnderPath_iff_nthOccurrence hw]; have hcnt := mem_boxLatticePaths.mp hw
  refine and_congr_right fun hx ↦ ?_
  rw [strictMono_fin_iff_adjacent]
  exact forall₂_congr fun u hu ↦ (lt_getD_ferrersSeq_iff_nthOccurrence_lt
      (by rw [hcnt]; exact hx _) (by rw [hcnt]; exact hx _)).symm
/-- Counterexample distinguishing $x_u < \pi_{u,v}(x_v)$ from $x_v < \pi_{u,v}(x_u)$ on
$d = 2$, $m = (1, 2)$, and $w = [0, 1, 1]$. -/
theorem pathVolume_swapped_indices_counterexample :
    ([0, 1, 1] : List (Fin 2)) ∈ boxLatticePaths ![1, 2] ∧
      pathVolume ![1, 2] ([0, 1, 1] : List (Fin 2)) = 2 ∧
      ((Fintype.piFinset fun i : Fin 2 ↦ Finset.range (![1, 2] i)).filter fun x ↦
        x 1 < (ferrersSeq 0 1 ([0, 1, 1] : List (Fin 2))).getD (x 0) 0).card = 1 := by
  refine ⟨mem_boxLatticePaths.mpr fun i ↦ by fin_cases i <;> rfl, by decide, by decide⟩
/-- Recursive restricted partition sequence $S(\Pi)$ associated with `w` in box `m`. -/
@[expose] def restrictedPartSeq : ∀ {d : ℕ} (_ : Fin d → ℕ) (_ : List (Fin d)), List ℕ
  | 0, _, _ => [0]
  | 1, m, _ => List.range (m 0 + 1)
  | d' + 2, m, w =>
    let prev := restrictedPartSeq (Fin.init m) (initProjection w)
    let π := ferrersSeq ⟨d', by omega⟩ (Fin.last (d' + 1)) w
    (List.range (m (Fin.last (d' + 1)) + 1)).map fun t ↦
      ∑ i ∈ Finset.range t, prev.getD (π.getD i 0) 0
@[simp, grind =] theorem restrictedPartSeq_zero (m : Fin 0 → ℕ) (w : List (Fin 0)) :
    restrictedPartSeq m w = [0] := rfl
@[simp, grind =] theorem restrictedPartSeq_one (m : Fin 1 → ℕ) (w : List (Fin 1)) :
    restrictedPartSeq m w = List.range (m 0 + 1) := rfl
theorem restrictedPartSeq_succ_succ {d' : ℕ} (m : Fin (d' + 2) → ℕ) (w : List (Fin (d' + 2))) :
    restrictedPartSeq m w =
      let prev := restrictedPartSeq (Fin.init m) (initProjection w)
      let π := ferrersSeq ⟨d', by omega⟩ (Fin.last (d' + 1)) w
      (List.range (m (Fin.last (d' + 1)) + 1)).map fun t ↦
        ∑ i ∈ Finset.range t, prev.getD (π.getD i 0) 0 := rfl
@[simp, grind =] theorem length_restrictedPartSeq {d : ℕ} (hd : 1 ≤ d) (m : Fin d → ℕ)
    (w : List (Fin d)) : (restrictedPartSeq m w).length = m ⟨d - 1, by omega⟩ + 1 := by
  match d with
  | 0 => omega
  | 1 => simp
  | d' + 2 => rw [restrictedPartSeq_succ_succ, List.length_map, List.length_range]; rfl
@[grind =] theorem getD_zero_restrictedPartSeq {d : ℕ} (m : Fin d → ℕ) (w : List (Fin d)) :
    (restrictedPartSeq m w).getD 0 0 = 0 := by
  match d with
  | 0 => rfl
  | 1 =>
    have hlt : 0 < (List.range (m 0 + 1)).length := by simp
    rw [restrictedPartSeq_one, List.getD_eq_getElem _ _ hlt, List.getElem_range]
  | d' + 2 =>
    rw [restrictedPartSeq_succ_succ]; dsimp only
    have hlt : 0 < ((List.range (m (Fin.last (d' + 1)) + 1)).map fun t ↦ ∑ i ∈ Finset.range t,
          (restrictedPartSeq (Fin.init m) (initProjection w)).getD
            ((ferrersSeq ⟨d', by omega⟩ (Fin.last (d' + 1)) w).getD i 0) 0).length := by simp
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range, Finset.range_zero,
      Finset.sum_empty]
theorem restrictedPartSeq_two {m : Fin 2 → ℕ} {w : List (Fin 2)} (hw : w ∈ boxLatticePaths m) :
    restrictedPartSeq m w =
      (List.range (m 1 + 1)).map fun t ↦ ∑ i ∈ Finset.range t, (ferrersSeq 0 1 w).getD i 0 := by
  rw [restrictedPartSeq_succ_succ]; dsimp only
  have hw0 : w.count 0 = m 0 := (mem_boxLatticePaths.mp hw) 0
  have hw1 : w.count 1 = m 1 := (mem_boxLatticePaths.mp hw) 1; rw [restrictedPartSeq_one]
  change (List.range (m 1 + 1)).map (fun t ↦
      ∑ i ∈ Finset.range t, (List.range (m 0 + 1)).getD ((ferrersSeq 0 1 w).getD i 0) 0) = _
  refine List.map_congr_left fun t ht ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have ht_le : t ≤ m 1 := by simp at ht; omega
  have hi_len : i < (ferrersSeq 0 1 w).length := by rw [length_ferrersSeq, hw1]; simp at hi; omega
  have hbound : (ferrersSeq 0 1 w).getD i 0 ≤ m 0 := by
    rw [List.getD_eq_getElem _ _ hi_len, ← hw0]
    exact le_count_of_mem_ferrersSeq (List.getElem_mem hi_len)
  have hrng : (ferrersSeq 0 1 w).getD i 0 < (List.range (m 0 + 1)).length := by
    rw [List.length_range]; exact Nat.lt_succ_of_le hbound
  rw [List.getD_eq_getElem _ _ hrng, List.getElem_range]
theorem restrictedPartSeq_three {m : Fin 3 → ℕ} {w : List (Fin 3)} (hw : w ∈ boxLatticePaths m) :
    restrictedPartSeq m w = (List.range (m 2 + 1)).map fun t ↦
        ∑ i₂ ∈ Finset.range t, ∑ i₁ ∈ Finset.range ((ferrersSeq 1 2 w).getD i₂ 0),
            (ferrersSeq 0 1 w).getD i₁ 0 := by
  rw [restrictedPartSeq_succ_succ]; dsimp only
  rw [restrictedPartSeq_two (initProjection_mem_boxLatticePaths hw),
    ferrersSeq_initProjection 0 1 w]
  have hw1 : w.count 1 = m 1 := (mem_boxLatticePaths.mp hw) 1
  have hw2 : w.count 2 = m 2 := (mem_boxLatticePaths.mp hw) 2
  change (List.range (m 2 + 1)).map (fun t ↦ ∑ i₂ ∈ Finset.range t,
      ((List.range (m 1 + 1)).map fun s ↦ ∑ i₁ ∈ Finset.range s, (ferrersSeq 0 1 w).getD i₁ 0).getD
          ((ferrersSeq 1 2 w).getD i₂ 0) 0) = _
  refine List.map_congr_left fun t ht ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
  have ht_le : t ≤ m 2 := by simp at ht; omega
  have hi₂_len : i₂ < (ferrersSeq 1 2 w).length := by
    rw [length_ferrersSeq, hw2]; simp at hi₂; omega
  have hbound : (ferrersSeq 1 2 w).getD i₂ 0 ≤ m 1 := by
    rw [List.getD_eq_getElem _ _ hi₂_len, ← hw1]
    exact le_count_of_mem_ferrersSeq (List.getElem_mem hi₂_len)
  have hrng : (ferrersSeq 1 2 w).getD i₂ 0 <
      ((List.range (m 1 + 1)).map fun s ↦
        ∑ i₁ ∈ Finset.range s, (ferrersSeq 0 1 w).getD i₁ 0).length := by
    rw [List.length_map, List.length_range]; exact Nat.lt_succ_of_le hbound
  rw [List.getD_eq_getElem _ _ hrng, List.getElem_map, List.getElem_range]
private theorem getD_restrictedPartSeq_eq_card_filter :
    ∀ {d : ℕ} (hd : 1 ≤ d) {m : Fin d → ℕ} {w : List (Fin d)}
      (_ : w ∈ boxLatticePaths m) {t : ℕ} (_ : t ≤ m ⟨d - 1, by omega⟩),
      (restrictedPartSeq m w).getD t 0 =
        ((cellsUnderPath m w).filter fun x ↦ x ⟨d - 1, by omega⟩ < t).card
  | 0, hd, _, _, _, _, _ => by omega
  | 1, _, m, w, _, t, ht => by
    have ht0 : t ≤ m 0 := ht
    have hlt : t < (List.range (m 0 + 1)).length := by simp; omega
    rw [restrictedPartSeq_one, List.getD_eq_getElem _ _ hlt, List.getElem_range]; symm
    have hbij : ((cellsUnderPath m w).filter fun x ↦ x 0 < t).card = (Finset.range t).card := by
      refine Finset.card_nbij' (fun x ↦ x 0) (fun k _ ↦ k) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, mem_cellsUnderPath] at hx
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hx.2)
      · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
        simp only [Finset.mem_coe, Finset.mem_filter, mem_cellsUnderPath]
        refine ⟨⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩, hk⟩
        · fin_cases i; exact lt_of_lt_of_le hk ht0
        · fin_cases u; fin_cases v; simp at huv
      · intro x _; ext i; fin_cases i; rfl
      · intro _ _; rfl
    exact hbij.trans (Finset.card_range t)
  | d' + 2, _, m, w, hw, t, ht => by
    let prev := restrictedPartSeq (Fin.init m) (initProjection w)
    let π := ferrersSeq ⟨d', by omega⟩ (Fin.last (d' + 1)) w
    have ht_last : t ≤ m (Fin.last (d' + 1)) := ht
    have hlt : t < ((List.range (m (Fin.last (d' + 1)) + 1)).map fun s ↦
        ∑ i ∈ Finset.range s, prev.getD (π.getD i 0) 0).length := by
      rw [List.length_map, List.length_range]; exact Nat.lt_succ_of_le ht_last
    rw [restrictedPartSeq_succ_succ]
    change ((List.range (m (Fin.last (d' + 1)) + 1)).map fun s ↦
        ∑ i ∈ Finset.range s, prev.getD (π.getD i 0) 0).getD t 0 = _
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]
    have hinit_mem : initProjection w ∈ boxLatticePaths (Fin.init m) :=
      initProjection_mem_boxLatticePaths hw
    have hw_cnt := mem_boxLatticePaths.mp hw
    have hterm : ∀ k ∈ Finset.range t, prev.getD (π.getD k 0) 0 =
          ((cellsUnderPath (Fin.init m) (initProjection w)).filter fun y ↦
            y ⟨d', by omega⟩ < π.getD k 0).card := fun k hk ↦ by
      have hk_len : k < π.length := by
        rw [Finset.mem_range] at hk; simp only [π, length_ferrersSeq, hw_cnt (Fin.last (d' + 1))]
        exact lt_of_lt_of_le hk ht_last
      have hbound : π.getD k 0 ≤ (Fin.init m) ⟨d', by omega⟩ := by
        rw [List.getD_eq_getElem _ _ hk_len]
        simpa [Fin.init, hw_cnt ⟨d', by omega⟩] using
          le_count_of_mem_ferrersSeq (List.getElem_mem hk_len)
      exact getD_restrictedPartSeq_eq_card_filter (by omega : 1 ≤ d' + 1) hinit_mem hbound
    rw [Finset.sum_congr rfl hterm, ← Finset.card_sigma]
    refine Finset.card_nbij' (fun p ↦ Fin.snoc p.2 p.1)
      (fun x ↦ ⟨x (Fin.last (d' + 1)), Fin.init x⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        mem_cellsUnderPath_iff_adjacent hinit_mem] at hp
      obtain ⟨hk_lt, ⟨hy_lt, hy_adj⟩, hy_last⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_filter, mem_cellsUnderPath_iff_adjacent hw]
      refine ⟨⟨?_, fun u hu ↦ ?_⟩, ?_⟩
      · intro i
        refine Fin.lastCases (by simp only [Fin.snoc_last]; exact lt_of_lt_of_le hk_lt ht_last)
          (fun j ↦ by simpa [Fin.snoc_castSucc, Fin.init] using hy_lt j) i
      · by_cases hud : u + 1 < d' + 1
        · have hcast1 : (⟨u, by omega⟩ : Fin (d' + 2)) = (⟨u, by omega⟩ : Fin (d' + 1)).castSucc :=
            rfl
          have hcast2 : (⟨u + 1, hu⟩ : Fin (d' + 2)) = (⟨u + 1, hud⟩ : Fin (d' + 1)).castSucc :=
            rfl
          rw [hcast1, hcast2, Fin.snoc_castSucc, Fin.snoc_castSucc, ← ferrersSeq_initProjection]
          exact hy_adj u hud
        · have hu_eq : u = d' := by omega
          have hcast1 : (⟨u, by omega⟩ : Fin (d' + 2)) =
              (⟨d', by omega⟩ : Fin (d' + 1)).castSucc := Fin.ext hu_eq
          have hcast2 : (⟨u + 1, hu⟩ : Fin (d' + 2)) = Fin.last (d' + 1) :=
            Fin.ext (by simp [hu_eq])
          rw [hcast1, hcast2, Fin.snoc_castSucc, Fin.snoc_last]; exact hy_last
      · have hlast_eq : (⟨d' + 2 - 1, by omega⟩ : Fin (d' + 2)) = Fin.last (d' + 1) := rfl
        rw [hlast_eq, Fin.snoc_last]; exact hk_lt
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, mem_cellsUnderPath_iff_adjacent hw] at hx
      obtain ⟨⟨hx_lt, hx_adj⟩, hx_t⟩ := hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        mem_cellsUnderPath_iff_adjacent hinit_mem]
      refine ⟨hx_t, ⟨fun j ↦ hx_lt j.castSucc, fun u hud ↦ ?_⟩, ?_⟩
      · simp only [Fin.init, ferrersSeq_initProjection]; exact hx_adj u (by omega)
      · have hlast_eq : (⟨d' + 1, by omega⟩ : Fin (d' + 2)) = Fin.last (d' + 1) := rfl
        have hadj_d := hx_adj d' (by omega); rw [hlast_eq] at hadj_d; exact hadj_d
    · intro ⟨k, y⟩ _; ext <;> simp
    · intro x _; exact Fin.snoc_init_self x
/-- For `d ≥ 1` and `w ∈ boxLatticePaths m`, `pathVolume m w` equals the final entry of
`restrictedPartSeq m w` at index `m ⟨d - 1, _⟩`. -/
theorem pathVolume_eq_getD_restrictedPartSeq {d : ℕ} (hd : 1 ≤ d) {m : Fin d → ℕ}
    {w : List (Fin d)} (hw : w ∈ boxLatticePaths m) :
    pathVolume m w = (restrictedPartSeq m w).getD (m ⟨d - 1, by omega⟩) 0 := by
  rw [getD_restrictedPartSeq_eq_card_filter hd hw le_rfl, pathVolume_def,
    Finset.filter_eq_self.mpr fun x hx ↦ (mem_cellsUnderPath.mp hx).1 ⟨d - 1, by omega⟩]
private theorem sum_range_getD_map (g : ℕ → ℕ) (xs : List ℕ) :
    ∑ i ∈ Finset.range xs.length, g (xs.getD i 0) = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    have h0 : (x :: xs).getD 0 0 = x := rfl
    have hs : ∀ k, (x :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ ↦ rfl
    simp_rw [h0, hs, ih, add_comm]
/-- **Fundamental Volume-Partition Theorem**: for `d ≥ 1` and `w ∈ boxLatticePaths m` in dimension
`d + 1`, `pathVolume m w` equals the sequence dot product of the prefix `restrictedPartSeq` with
the part-multiplicity sequence of `ferrersSeq ⟨d - 1, _⟩ (Fin.last d) w`. -/
theorem pathVolume_eq_seqDot {d : ℕ} (hd : 1 ≤ d) {m : Fin (d + 1) → ℕ}
    {w : List (Fin (d + 1))} (hw : w ∈ boxLatticePaths m) :
    pathVolume m w = seqDot (restrictedPartSeq (Fin.init m) (initProjection w))
        (partMult (m ⟨d - 1, by omega⟩) (ferrersSeq ⟨d - 1, by omega⟩ (Fin.last d) w)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  let prev := restrictedPartSeq (Fin.init m) (initProjection w)
  let π := ferrersSeq ⟨d', by omega⟩ (Fin.last (d' + 1)) w
  have hprev_len : prev.length = m ⟨d', by omega⟩ + 1 := by simp [prev, Fin.init]
  have hmult_len : (partMult (m ⟨d', by omega⟩) π).length = m ⟨d', by omega⟩ + 1 :=
    length_partMult _ _
  rw [pathVolume_eq_getD_restrictedPartSeq (by omega : 1 ≤ d' + 2) hw]
  have hlast : (restrictedPartSeq m w).getD (m (Fin.last (d' + 1))) 0 =
      ∑ i ∈ Finset.range (m (Fin.last (d' + 1))), prev.getD (π.getD i 0) 0 := by
    rw [restrictedPartSeq_succ_succ]; have hlt : m (Fin.last (d' + 1)) <
        ((List.range (m (Fin.last (d' + 1)) + 1)).map fun t ↦
          ∑ i ∈ Finset.range t, prev.getD (π.getD i 0) 0).length := by simp
    change ((List.range (m (Fin.last (d' + 1)) + 1)).map fun t ↦
        ∑ i ∈ Finset.range t, prev.getD (π.getD i 0) 0).getD (m (Fin.last (d' + 1))) 0 = _
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]
  change (restrictedPartSeq m w).getD (m (Fin.last (d' + 1))) 0 =
      seqDot prev (partMult (m ⟨d', by omega⟩) π)
  rw [hlast, seqDot_eq_sum_range_of_length hprev_len hmult_len]
  have hcongr : ∑ r ∈ Finset.range (m ⟨d', by omega⟩ + 1),
      prev.getD r 0 * (partMult (m ⟨d', by omega⟩) π).getD r 0 =
      ∑ r ∈ Finset.range (m ⟨d', by omega⟩ + 1), prev.getD r 0 * π.count r :=
    Finset.sum_congr rfl fun r hr ↦ by rw [getD_partMult π (by simp at hr; omega)]
  have hw_cnt := mem_boxLatticePaths.mp hw
  have hπ_le : ∀ x ∈ π, x ≤ m ⟨d', by omega⟩ := fun x hx ↦
    (le_count_of_mem_ferrersSeq hx).trans (hw_cnt ⟨d', by omega⟩).le
  have hπ_len : π.length = m (Fin.last (d' + 1)) := by
    rw [length_ferrersSeq, hw_cnt (Fin.last (d' + 1))]
  rw [hcongr, sum_range_mul_count_eq_sum_map (fun r ↦ prev.getD r 0) hπ_le, ← hπ_len,
    sum_range_getD_map (fun r ↦ prev.getD r 0) π]

/-! ### 4. Exact Partition Degeneracy (Fiber Cardinality) and Worked Example -/
private def initInterleave {d : ℕ} (u : List (Fin (d + 1))) (N : ℕ) :
    Finset (List (Fin (d + 2))) :=
  (boxLatticePaths (Fin.snoc (fun i ↦ u.count i) N)).filter fun w ↦ initProjection w = u
private theorem mem_initInterleave {d : ℕ} {u : List (Fin (d + 1))} {N : ℕ}
    {w : List (Fin (d + 2))} :
    w ∈ initInterleave u N ↔ w.count (Fin.last (d + 1)) = N ∧ initProjection w = u := by
  rw [initInterleave, Finset.mem_filter, mem_boxLatticePaths]
  refine ⟨fun ⟨hw, hinit⟩ ↦ ⟨by simpa using hw (Fin.last (d + 1)), hinit⟩, fun ⟨hlast, hinit⟩ ↦
    ⟨fun x ↦ Fin.lastCases (by simpa using hlast)
      (fun i ↦ by simp [Fin.snoc_castSucc, ← hinit, count_initProjection]) x, hinit⟩⟩
private theorem initProjection_replicate_last {d : ℕ} (N : ℕ) :
    initProjection (List.replicate N (Fin.last (d + 1))) = [] := by
  induction N with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, initProjection_cons_last, ih]
private theorem eq_replicate_of_all {α : Type*} [DecidableEq α] {b : α} :
    ∀ {w : List α}, (∀ x ∈ w, x = b) → w = List.replicate (w.count b) b
  | [], _ => rfl
  | x :: xs, hall => by
    have hx := hall x List.mem_cons_self; subst hx
    rw [List.count_cons_self, List.replicate_succ,
      ← eq_replicate_of_all fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)]
private theorem map_castSucc_initProjection {d : ℕ} :
    ∀ {w : List (Fin (d + 2))}, w.count (Fin.last (d + 1)) = 0 →
      (initProjection w).map Fin.castSucc = w
  | [], _ => rfl
  | x :: xs, hcnt => by
    have : ∀ z : Fin (d + 2), (z :: xs).count (Fin.last (d + 1)) = 0 →
          (initProjection (z :: xs)).map Fin.castSucc = z :: xs := fun z ↦ Fin.lastCases
        (fun h0 ↦ by exfalso; rw [List.count_cons_self] at h0; omega)
        (fun i h0 ↦ by
          rw [List.count_cons_of_ne (Fin.castSucc_ne_last i)] at h0
          rw [initProjection_cons_castSucc, List.map_cons, map_castSucc_initProjection h0]) z
    exact this x hcnt
private theorem count_last_map_castSucc {d : ℕ} :
    ∀ (u : List (Fin (d + 1))), (u.map Fin.castSucc).count (Fin.last (d + 1)) = 0 ∧
      initProjection (u.map Fin.castSucc) = u
  | [] => ⟨rfl, rfl⟩
  | i :: us => by
    obtain ⟨h1, h2⟩ := count_last_map_castSucc us
    exact ⟨by rw [List.map_cons, List.count_cons_of_ne (Fin.castSucc_ne_last i), h1],
      by rw [List.map_cons, initProjection_cons_castSucc, h2]⟩
private theorem card_initInterleave {d : ℕ} :
    ∀ (u : List (Fin (d + 1))) (N : ℕ), (initInterleave u N).card = Nat.choose (N + u.length) N
  | [], N => by
    have hset : initInterleave ([] : List (Fin (d + 1))) N =
        {List.replicate N (Fin.last (d + 1))} := by
      ext w; rw [mem_initInterleave, Finset.mem_singleton]
      refine ⟨fun ⟨hcnt, hinit⟩ ↦ ?_, fun h ↦ by
        subst h; exact ⟨by simp, initProjection_replicate_last N⟩⟩
      rw [← hcnt]
      refine eq_replicate_of_all fun x hx ↦ Fin.lastCases (fun _ ↦ rfl) (fun i hi ↦ ?_) x hx
      have hc : 0 < w.count i.castSucc := List.count_pos_iff.mpr hi
      rw [← count_initProjection, hinit] at hc; simp at hc
    rw [hset, Finset.card_singleton, List.length_nil, add_zero, Nat.choose_self]
  | u, 0 => by
    have hset : initInterleave u 0 = {u.map Fin.castSucc} := by
      ext w; rw [mem_initInterleave, Finset.mem_singleton]
      exact ⟨fun ⟨hcnt, hinit⟩ ↦ by rw [← hinit, map_castSucc_initProjection hcnt],
        fun h ↦ by subst h; exact count_last_map_castSucc u⟩
    rw [hset, Finset.card_singleton, Nat.choose_zero_right]
  | y :: u, N + 1 => by
    let S₁ : Finset (List (Fin (d + 2))) := (initInterleave (y :: u) N).map
        ⟨List.cons (Fin.last (d + 1)), fun _ _ h ↦ (List.cons.inj h).2⟩
    let S₂ : Finset (List (Fin (d + 2))) :=
      (initInterleave u (N + 1)).map ⟨List.cons y.castSucc, fun _ _ h ↦ (List.cons.inj h).2⟩
    have hdecomp : initInterleave (y :: u) (N + 1) = S₁ ∪ S₂ := by
      ext w; rw [mem_initInterleave, Finset.mem_union]
      refine ⟨fun ⟨hcnt, hinit⟩ ↦ ?_, fun h ↦ ?_⟩
      · cases w with
        | nil => simp at hinit
        | cons x xs =>
          exact Fin.lastCases (motive := fun z ↦ (z :: xs).count (Fin.last (d + 1)) = N + 1 →
            initProjection (z :: xs) = y :: u → z :: xs ∈ S₁ ∨ z :: xs ∈ S₂)
            (fun hc hi ↦ by
              left; rw [Finset.mem_map]; rw [List.count_cons_self] at hc
              rw [initProjection_cons_last] at hi
              exact ⟨xs, mem_initInterleave.mpr ⟨by omega, hi⟩, rfl⟩)
            (fun i hc hi ↦ by
              right; rw [Finset.mem_map]
              rw [initProjection_cons_castSucc, List.cons.injEq] at hi; obtain ⟨rfl, hxs⟩ := hi
              rw [List.count_cons_of_ne (Fin.castSucc_ne_last i)] at hc
              exact ⟨xs, mem_initInterleave.mpr ⟨hc, hxs⟩, rfl⟩) x hcnt hinit
      · rcases h with hw₁ | hw₂
        · rw [Finset.mem_map] at hw₁; obtain ⟨xs, hxs, rfl⟩ := hw₁
          obtain ⟨hcnt, hinit⟩ := mem_initInterleave.mp hxs
          change (Fin.last (d + 1) :: xs).count (Fin.last (d + 1)) = N + 1 ∧
            initProjection (Fin.last (d + 1) :: xs) = y :: u
          rw [List.count_cons_self, initProjection_cons_last]; exact ⟨by omega, hinit⟩
        · rw [Finset.mem_map] at hw₂; obtain ⟨xs, hxs, rfl⟩ := hw₂
          obtain ⟨hcnt, hinit⟩ := mem_initInterleave.mp hxs
          change (y.castSucc :: xs).count (Fin.last (d + 1)) = N + 1 ∧
            initProjection (y.castSucc :: xs) = y :: u
          rw [List.count_cons_of_ne (Fin.castSucc_ne_last y), initProjection_cons_castSucc, hinit]
          exact ⟨hcnt, rfl⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rw [Finset.mem_map] at hw₁ hw₂; obtain ⟨_, _, rfl⟩ := hw₁; obtain ⟨_, _, hcons⟩ := hw₂
      exact Fin.castSucc_ne_last y (List.cons.inj hcons).1
    rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      card_initInterleave (y :: u) N, card_initInterleave u (N + 1)]
    simp only [List.length_cons]
    rw [show N + (u.length + 1) = N + u.length + 1 by omega,
      show N + 1 + u.length = N + u.length + 1 by omega,
      show N + 1 + (u.length + 1) = (N + u.length + 1) + 1 by omega,
      Nat.choose_succ_succ (N + u.length + 1) N]
termination_by u N => u.length + N
private theorem split_first_elem {α : Type*} [DecidableEq α] :
    ∀ {w : List α} {a : α}, 0 < w.count a → ∃ (u v : List α), u.count a = 0 ∧ w = u ++ a :: v
  | [], _, h => by simp at h
  | x :: w, a, h => by
    by_cases hxa : x = a
    · subst hxa; exact ⟨[], w, rfl, rfl⟩
    · rw [List.count_cons_of_ne hxa] at h; obtain ⟨u, v, hu0, rfl⟩ := split_first_elem h
      exact ⟨x :: u, v, by simp [List.count_cons_of_ne hxa, hu0], rfl⟩
private theorem split_first_unique {α : Type*} [DecidableEq α] {a : α} :
    ∀ {u₁ v₁ u₂ v₂ : List α}, u₁.count a = 0 → u₂.count a = 0 →
      u₁ ++ a :: v₁ = u₂ ++ a :: v₂ → u₁ = u₂ ∧ v₁ = v₂
  | [], _, [], _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, x :: _, _, _, hu₂, h => by
    have hxa : a = x := (List.cons.inj h).1; subst hxa; simp at hu₂
  | x :: _, _, [], _, hu₁, _, h => by
    have hxa : x = a := (List.cons.inj h).1; subst hxa; simp at hu₁
  | x₁ :: u₁, v₁, x₂ :: u₂, v₂, hu₁, hu₂, h => by
    obtain ⟨rfl, htl⟩ := List.cons.inj h
    have hx₁ : x₁ ≠ a := fun heq ↦ by subst heq; simp at hu₁
    rw [List.count_cons_of_ne hx₁] at hu₁ hu₂
    exact ⟨congrArg (x₁ :: ·) (split_first_unique hu₁ hu₂ htl).1,
      (split_first_unique hu₁ hu₂ htl).2⟩
private def projFiber {d : ℕ} (w₀ : List (Fin (d + 1))) (w₂ : List (Fin 2)) :
    Finset (List (Fin (d + 2))) :=
  (boxLatticePaths (Fin.snoc (fun i ↦ w₀.count i) (w₂.count 1))).filter fun w ↦
    initProjection w = w₀ ∧ faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) w = w₂
private theorem mem_projFiber {d : ℕ} {w₀ : List (Fin (d + 1))} {w₂ : List (Fin 2)}
    {w : List (Fin (d + 2))} :
    w ∈ projFiber w₀ w₂ ↔ initProjection w = w₀ ∧
        faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) w = w₂ := by
  rw [projFiber, Finset.mem_filter, mem_boxLatticePaths]
  refine ⟨fun h ↦ h.2, fun ⟨hinit, hface⟩ ↦ ⟨fun x ↦ ?_, hinit, hface⟩⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [← hface, count_one_faceProjection (Fin.castSucc_ne_last _)]
  · simp [Fin.snoc_castSucc, ← hinit, count_initProjection]
private theorem faceProjection_eq_replicate_one_of_count_zero {d : ℕ} {i j : Fin d}
    (hij : i ≠ j) {p : List (Fin d)} (hp : p.count i = 0) :
    faceProjection i j p = List.replicate (p.count j) 1 := by
  have hc0 : (faceProjection i j p).count 0 = 0 := by rw [count_zero_faceProjection, hp]
  rw [← count_one_faceProjection hij p]; exact eq_replicate_one_of_count_zero_eq_zero hc0
private theorem sum_count_castSucc_of_count_last_eq_zero {d : ℕ} {u : List (Fin (d + 1))}
    (hu : u.count (Fin.last d) = 0) : ∑ l : Fin d, u.count l.castSucc = u.length := by
  rw [length_eq_sum_count u, Fin.sum_univ_castSucc, hu, add_zero]
private theorem nthOccurrence_zero_append_cons {α : Type*} [DecidableEq α] {a : α} :
    ∀ {p₁ : List α} (p₂ : List α), p₁.count a = 0 → nthOccurrence a (p₁ ++ a :: p₂) 0 = p₁.length
  | [], _, _ => by simp [nthOccurrence]
  | x :: xs, p₂, hp => by
    have hxa : x ≠ a := fun h ↦ by subst h; simp at hp
    rw [List.count_cons_of_ne hxa] at hp
    simp [nthOccurrence, hxa, nthOccurrence_zero_append_cons p₂ hp]
private theorem drop_length_succ_append_cons {α : Type*} :
    ∀ (p₁ : List α) (a : α) (p₂ : List α), (p₁ ++ a :: p₂).drop (p₁.length + 1) = p₂
  | [], _, _ => rfl
  | _ :: xs, a, p₂ => drop_length_succ_append_cons xs a p₂
private theorem card_projFiber_aux {d : ℕ} :
    ∀ (M : ℕ) {w₀ : List (Fin (d + 1))} {w₂ : List (Fin 2)},
      w₀.count (Fin.last d) = M → w₂.count 0 = M → (projFiber w₀ w₂).card =
        ∏ r ∈ Finset.range (M + 1), Nat.choose
            ((ferrersSeq2D w₂).count r +
              ∑ l : Fin d, (ferrersSeq (Fin.last d) l.castSucc w₀).count r)
            ((ferrersSeq2D w₂).count r)
  | 0, w₀, w₂, hw₀, hw₂ => by
    let a : Fin (d + 1) := Fin.last d
    have hw₂_eq : w₂ = List.replicate (w₂.count 1) 1 := eq_replicate_one_of_count_zero_eq_zero hw₂
    have hset : projFiber w₀ w₂ = initInterleave w₀ (w₂.count 1) := by
      ext w; rw [mem_projFiber, mem_initInterleave]
      refine ⟨fun ⟨hinit, hface⟩ ↦
        ⟨by rw [← count_one_faceProjection (Fin.castSucc_ne_last _), hface], hinit⟩,
        fun ⟨hcnt, hinit⟩ ↦ ⟨hinit, ?_⟩⟩
      have hca : w.count a.castSucc = 0 := by rw [← count_initProjection, hinit, hw₀]
      rw [faceProjection_eq_replicate_one_of_count_zero (Fin.castSucc_ne_last _) hca,
        hcnt, ← hw₂_eq]
    rw [hset, card_initInterleave, Finset.range_one, Finset.prod_singleton]
    have hfer₂ : (ferrersSeq2D w₂).count 0 = w₂.count 1 := by
      conv_lhs => rw [hw₂_eq]
      simp [ferrersSeq_replicate_right (by decide : (0 : Fin 2) ≠ 1)]
    have hfer₀ : ∑ l : Fin d, (ferrersSeq a l.castSucc w₀).count 0 = w₀.length := by
      have hl : ∀ l : Fin d, (ferrersSeq a l.castSucc w₀).count 0 = w₀.count l.castSucc := fun l ↦
        by rw [ferrersSeq_eq_replicate_zero_of_count_eq_zero hw₀]; simp
      simp_rw [hl]; exact sum_count_castSucc_of_count_last_eq_zero hw₀
    rw [hfer₂, hfer₀]
  | M + 1, w₀, w₂, hw₀, hw₂ => by
    have hne : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
    obtain ⟨u₀, w₀', hu₀_zero, rfl⟩ := split_first_elem (show 0 < w₀.count (Fin.last d) by omega)
    obtain ⟨k, w₂', rfl⟩ := split_first_zero_fin2 (show 0 < w₂.count 0 by omega)
    have hw₀' : w₀'.count (Fin.last d) = M := by
      rw [List.count_append, hu₀_zero, zero_add, List.count_cons_self] at hw₀; omega
    have hw₂' : w₂'.count 0 = M := by
      simp only [List.count_append, count_zero_replicate_one_fin2, zero_add,
        List.count_cons_self] at hw₂; omega
    have hbij : (projFiber (u₀ ++ Fin.last d :: w₀') (List.replicate k 1 ++ 0 :: w₂')).card =
        (initInterleave u₀ k ×ˢ projFiber w₀' w₂').card := by
      refine Finset.card_nbij'
        (fun w ↦
          let idx := nthOccurrence (Fin.last d).castSucc w 0
          (w.take idx, w.drop (idx + 1)))
        (fun p ↦ p.1 ++ (Fin.last d).castSucc :: p.2) ?_ ?_ ?_ ?_
      · intro w hw; obtain ⟨hinit, hface⟩ := mem_projFiber.mp (Finset.mem_coe.mp hw)
        have hpos : 0 < w.count (Fin.last d).castSucc := by
          rw [← count_initProjection, hinit, List.count_append, List.count_cons_self]; omega
        let idx := nthOccurrence (Fin.last d).castSucc w 0
        have hlt : idx < w.length := nthOccurrence_lt_length hpos
        have hget : w[idx]'hlt = (Fin.last d).castSucc := getElem_nthOccurrence hpos
        have htake0 : (w.take idx).count (Fin.last d).castSucc = 0 := count_take_nthOccurrence hpos
        have hsplit_w : w = w.take idx ++ (Fin.last d).castSucc :: w.drop (idx + 1) := by
          conv_lhs => rw [← List.take_append_drop idx w, List.drop_eq_getElem_cons hlt, hget]
        rw [hsplit_w, initProjection_append, initProjection_cons_castSucc] at hinit
        have hu_proj0 : (initProjection (w.take idx)).count (Fin.last d) = 0 := by
          rw [count_initProjection, htake0]
        obtain ⟨hu_eq, hw'_init⟩ := split_first_unique hu_proj0 hu₀_zero hinit
        have hface_split : faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) w =
            faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) (w.take idx) ++
              0 :: faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) (w.drop (idx + 1)) := by
          conv_lhs => rw [hsplit_w]
          rw [faceProjection_append, faceProjection_cons, ite_eq_left rfl]
        rw [hface_split] at hface
        have hfp0 : (faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) (w.take idx)).count 0 =
            0 := by rw [count_zero_faceProjection, htake0]
        obtain ⟨hfp_eq, hw'_face⟩ := split_first_unique hfp0 (count_zero_replicate_one_fin2 k) hface
        have hkb : (w.take idx).count (Fin.last (d + 1)) = k := by
          have := congrArg (List.count 1) hfp_eq; simpa [count_one_faceProjection hne] using this
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨mem_initInterleave.mpr ⟨hkb, hu_eq⟩, mem_projFiber.mpr ⟨hw'_init, hw'_face⟩⟩)
      · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
        obtain ⟨hkb, hu_eq⟩ := mem_initInterleave.mp hp1
        obtain ⟨hw'_init, hw'_face⟩ := mem_projFiber.mp hp2
        have hp1_a : p.1.count (Fin.last d).castSucc = 0 := by
          rw [← count_initProjection, hu_eq, hu₀_zero]
        refine Finset.mem_coe.mpr (mem_projFiber.mpr ⟨?_, ?_⟩)
        · rw [initProjection_append, initProjection_cons_castSucc, hu_eq, hw'_init]
        · rw [faceProjection_append, faceProjection_cons, ite_eq_left rfl,
            faceProjection_eq_replicate_one_of_count_zero hne hp1_a, hkb, hw'_face]
      · intro w hw; obtain ⟨hinit, _⟩ := mem_projFiber.mp (Finset.mem_coe.mp hw)
        have hpos : 0 < w.count (Fin.last d).castSucc := by
          rw [← count_initProjection, hinit, List.count_append, List.count_cons_self]; omega
        have hlt := nthOccurrence_lt_length hpos; have hget := getElem_nthOccurrence hpos
        dsimp only
        conv_rhs => rw [← List.take_append_drop (nthOccurrence (Fin.last d).castSucc w 0) w,
          List.drop_eq_getElem_cons hlt, hget]
      · intro ⟨p₁, p₂⟩ hp; obtain ⟨hp1, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
        obtain ⟨_, hu_eq⟩ := mem_initInterleave.mp hp1
        have hp1_a : p₁.count (Fin.last d).castSucc = 0 := by
          rw [← count_initProjection, hu_eq, hu₀_zero]
        dsimp only; rw [nthOccurrence_zero_append_cons p₂ hp1_a]
        exact Prod.ext List.take_left (drop_length_succ_append_cons p₁ _ p₂)
    rw [hbij, Finset.card_product, card_initInterleave,
      card_projFiber_aux M hw₀' hw₂', Finset.prod_range_succ' _ (M + 1)]
    have hseq₂ := ferrersSeq2D_replicate_append_cons k w₂'
    have hseq₀ : ∀ l : Fin d, ferrersSeq (Fin.last d) l.castSucc (u₀ ++ Fin.last d :: w₀') =
        List.replicate (u₀.count l.castSucc) 0 ++
          (ferrersSeq (Fin.last d) l.castSucc w₀').map (1 + ·) := fun l ↦ by
      rw [ferrersSeq_append, ferrersSeq_eq_replicate_zero_of_count_eq_zero hu₀_zero, hu₀_zero]
      simp [ferrersSeq_cons, (Fin.castSucc_ne_last l).symm]
    have hprod_eq : ∏ r ∈ Finset.range (M + 1), Nat.choose ((ferrersSeq2D w₂').count r +
          ∑ l : Fin d, (ferrersSeq (Fin.last d) l.castSucc w₀').count r)
          ((ferrersSeq2D w₂').count r) = ∏ r ∈ Finset.range (M + 1),
        Nat.choose ((ferrersSeq2D (List.replicate k 1 ++ 0 :: w₂')).count (r + 1) + ∑ l : Fin d,
            (ferrersSeq (Fin.last d) l.castSucc (u₀ ++ Fin.last d :: w₀')).count (r + 1))
          ((ferrersSeq2D (List.replicate k 1 ++ 0 :: w₂')).count (r + 1)) :=
      Finset.prod_congr rfl fun r _ ↦ by
        simp_rw [hseq₂, hseq₀, count_replicate_zero_append_map_succ]
    have hc₂0 : (ferrersSeq2D (List.replicate k 1 ++ 0 :: w₂')).count 0 = k := by
      rw [hseq₂, List.count_append, count_zero_map_one_add]; simp
    have hc₀0 : ∑ l : Fin d,
        (ferrersSeq (Fin.last d) l.castSucc (u₀ ++ Fin.last d :: w₀')).count 0 = u₀.length := by
      simp_rw [hseq₀, List.count_append, count_zero_map_one_add, add_zero,
        List.count_replicate_self]
      exact sum_count_castSucc_of_count_last_eq_zero hu₀_zero
    rw [hprod_eq, hc₂0, hc₀0, mul_comm]
/-- **Exact Partition Degeneracy Theorem** (dimension `d + 2` form): exact binomial-product
cardinality of the fiber of box lattice paths with prescribed `initProjection` and last-adjacent
`faceProjection`. -/
theorem card_filter_initProjection_faceProjection_succ {d : ℕ}
    {m : Fin (d + 2) → ℕ} {w₀ : List (Fin (d + 1))} (hw₀ : w₀ ∈ boxLatticePaths (Fin.init m))
    {w₂ : List (Fin 2)}
    (hw₂ : w₂ ∈ boxLatticePaths ![m (Fin.last d).castSucc, m (Fin.last (d + 1))]) :
    ((boxLatticePaths m).filter fun w ↦ initProjection w = w₀ ∧
        faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) w = w₂).card =
      ∏ r ∈ Finset.range (m (Fin.last d).castSucc + 1), Nat.choose
          ((ferrersSeq2D w₂).count r +
            ∑ l : Fin d, (ferrersSeq (Fin.last d) l.castSucc w₀).count r)
          ((ferrersSeq2D w₂).count r) := by
  have hw₀_cnt := mem_boxLatticePaths.mp hw₀; have hw₂_cnt := mem_boxLatticePaths.mp hw₂
  have hm_eq : Fin.snoc (fun i ↦ w₀.count i) (w₂.count 1) = m := funext fun x ↦
    Fin.lastCases (by simpa using hw₂_cnt 1)
      (fun i ↦ by simpa [Fin.snoc_castSucc, Fin.init] using hw₀_cnt i) x
  have hfib : ((boxLatticePaths m).filter fun w ↦ initProjection w = w₀ ∧
        faceProjection (Fin.last d).castSucc (Fin.last (d + 1)) w = w₂) = projFiber w₀ w₂ := by
    rw [projFiber, hm_eq]
  rw [hfib]; exact card_projFiber_aux (m (Fin.last d).castSucc)
    (by simpa [Fin.init] using hw₀_cnt (Fin.last d)) (by simpa using hw₂_cnt 0)
/-- **Exact Partition Degeneracy Theorem** (`d ≥ 1` form on `Fin (d + 1)`): exact cardinality of
the fiber of box lattice paths in `boxLatticePaths m` with prescribed `initProjection` and
`faceProjection ⟨d - 1, _⟩ (Fin.last d)`. -/
theorem card_filter_initProjection_faceProjection {d : ℕ} (hd : 1 ≤ d)
    {m : Fin (d + 1) → ℕ} {w₀ : List (Fin d)} (hw₀ : w₀ ∈ boxLatticePaths (Fin.init m))
    {w₂ : List (Fin 2)} (hw₂ : w₂ ∈ boxLatticePaths ![m ⟨d - 1, by omega⟩, m (Fin.last d)]) :
    ((boxLatticePaths m).filter fun w ↦
      initProjection w = w₀ ∧ faceProjection ⟨d - 1, by omega⟩ (Fin.last d) w = w₂).card =
      ∏ r ∈ Finset.range (m ⟨d - 1, by omega⟩ + 1), Nat.choose
          ((ferrersSeq2D w₂).count r + ∑ l : Fin (d - 1),
              (ferrersSeq ⟨d - 1, by omega⟩ (Fin.castLE (by omega) l.castSucc) w₀).count r)
          ((ferrersSeq2D w₂).count r) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact card_filter_initProjection_faceProjection_succ hw₀ hw₂
/-- Concrete $[4 \times 4 \times 4]$ worked-example lattice path
`[0, 0, 1, 2, 1, 2, 2, 0, 1, 1, 2, 0]` in `Fin 3`. -/
@[expose] def examplePath4 : List (Fin 3) := [0, 0, 1, 2, 1, 2, 2, 0, 1, 1, 2, 0]
theorem examplePath4_def :
    examplePath4 = ([0, 0, 1, 2, 1, 2, 2, 0, 1, 1, 2, 0] : List (Fin 3)) := rfl
theorem examplePath4_mem_boxLatticePaths : examplePath4 ∈ boxLatticePaths ![4, 4, 4] := by
  rw [mem_boxLatticePaths]; intro i; fin_cases i <;> rfl
theorem ferrersSeq_examplePath4 :
    ferrersSeq 0 1 examplePath4 = [2, 2, 3, 3] ∧ ferrersSeq 0 2 examplePath4 = [2, 2, 2, 3] ∧
      ferrersSeq 1 2 examplePath4 = [1, 2, 2, 4] := by decide
theorem restrictedPartSeq_init_examplePath4 :
    restrictedPartSeq ![4, 4] (initProjection examplePath4) = [0, 2, 4, 7, 10] := by decide
theorem restrictedPartSeq_examplePath4 :
    restrictedPartSeq ![4, 4, 4] examplePath4 = [0, 2, 6, 10, 20] := by decide
theorem pathVolume_examplePath4 : pathVolume ![4, 4, 4] examplePath4 = 20 := by
  rw [pathVolume_eq_getD_restrictedPartSeq (by omega : 1 ≤ 3) examplePath4_mem_boxLatticePaths]
  decide
/-- Exact partition degeneracy of `examplePath4`: there are `6` lattice paths in
`boxLatticePaths ![4, 4, 4]` sharing `initProjection examplePath4` and
`faceProjection 1 2 examplePath4`. -/
theorem degeneracy_examplePath4 :
    ((boxLatticePaths ![4, 4, 4]).filter fun w ↦ initProjection w = initProjection examplePath4 ∧
        faceProjection 1 2 w = faceProjection 1 2 examplePath4).card = 6 := by
  have hw₀ := @initProjection_mem_boxLatticePaths 2 ![4, 4, 4] examplePath4
    examplePath4_mem_boxLatticePaths
  have hw₂ := @faceProjection_mem_boxLatticePaths 3 ![4, 4, 4] 1 2 (by decide) examplePath4
    examplePath4_mem_boxLatticePaths
  have hcard := @card_filter_initProjection_faceProjection_succ 1 ![4, 4, 4]
    (initProjection examplePath4) hw₀ (faceProjection 1 2 examplePath4) hw₂
  have hval : ∏ r ∈ Finset.range ((![4, 4, 4] : Fin 3 → ℕ) 1 + 1), Nat.choose
        ((ferrersSeq2D (faceProjection 1 2 examplePath4)).count r +
          ∑ l : Fin 1, (ferrersSeq 1 l.castSucc (initProjection examplePath4)).count r)
        ((ferrersSeq2D (faceProjection 1 2 examplePath4)).count r) = 6 := by
    have hp2 : faceProjection (1 : Fin 3) 2 examplePath4 = [0, 1, 0, 1, 1, 0, 0, 1] := by decide
    have hp0 : initProjection examplePath4 = [0, 0, 1, 1, 0, 1, 1, 0] := by decide
    have hd1 : (![4, 4, 4] : Fin 3 → ℕ) 1 = 4 := rfl; rw [hd1, hp2, hp0]
    simp only [Fin.sum_univ_one]; decide
  exact hcard.trans hval

end Papers.arxiv_2105_07731
