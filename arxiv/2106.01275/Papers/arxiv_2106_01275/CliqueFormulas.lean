module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01275.ColorLowerBounds
public import Papers.arxiv_2106_01275.DisplacedCliques

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd-Clique Cardinality, General Color Lower Bounds, Closed Forms, and Recursive Counter

This module formalizes the clique-cardinality identity (``), the unified color
lower bound (``, ``), the closed-form clique polynomials
(``), and the recursive lower-bound counter (``) of
Section 3.2 of `arXiv:2106.01275v2`:

- **Odd-clique cardinality and general lower bound (``, ``)**:
  - `card_oddClique`: $|C'| = |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$ when $p < k$
    and $k + p$ is odd.
  - `dispColorLowerBound`, `dispColorLowerBound_le_dispChromaticNum`,
    `dispColorLowerBound_le_chromaticNumber_torus`, and `dispColorLowerBound_zero_disp`.
- **Closed-form clique formulas (``, $d = 1, 2, 3, 4$ in $\mathbb{Z}$ &
  $\mathbb{Q}$)**:
  - `card_evenClique_one`: $|C(1, \alpha, \beta)| = 2\alpha + 1$.
  - `card_evenClique_two`: $|C(2, \alpha, \beta)| = -2\beta^2 + 4\alpha\beta + 2\alpha + 1$.
  - `card_evenClique_three` & `card_evenClique_three_rat`.
  - `card_evenClique_four` & `card_evenClique_four_rat`.
- **Recursive lower-bound counter (``)**:
  - `recMinColorsPrinted`: verbatim formalization of `Min_Num_Colors` as printed in Algorithm 3.
  - `recCliqueDim` and `recMinColorsRepaired`: repaired recursive counter incorporating
    $\alpha = \lfloor \frac{k+p}{2} \rfloor$ in the first coordinate and the $(d-1)$-dimensional
    hyper-surface term when $k + p$ is odd, proved equal to `dispColorLowerBound` for all
    $d, p, k \in \mathbb{N}$ (`recMinColorsRepaired_eq_dispColorLowerBound`).

## Main declarations

- `Papers.arxiv_2106_01275.card_oddClique`,
  `Papers.arxiv_2106_01275.dispColorLowerBound`,
  `Papers.arxiv_2106_01275.dispColorLowerBound_le_dispChromaticNum`,
  `Papers.arxiv_2106_01275.dispColorLowerBound_le_chromaticNumber_torus`,
  `Papers.arxiv_2106_01275.dispColorLowerBound_zero_disp`
- `Papers.arxiv_2106_01275.card_evenClique_one`,
  `Papers.arxiv_2106_01275.card_evenClique_two`,
  `Papers.arxiv_2106_01275.card_evenClique_three`,
  `Papers.arxiv_2106_01275.card_evenClique_three_rat`,
  `Papers.arxiv_2106_01275.card_evenClique_four`,
  `Papers.arxiv_2106_01275.card_evenClique_four_rat`
- `Papers.arxiv_2106_01275.recMinColorsPrinted`, `Papers.arxiv_2106_01275.recCliqueDim`,
  `Papers.arxiv_2106_01275.recMinColorsRepaired`,
  `Papers.arxiv_2106_01275.recMinColorsRepaired_eq_dispColorLowerBound`

## Source correspondence

- `Sections/Probing_w_Displacements.tex` (`arXiv:2106.01275v2`):
  `` (lines 122–130), `` (lines 248–259).
- `Tables/FormulaTable.tex`: ``.
- `Algorithms/RecursiveAlg.tex`: ``.

## Formalization Notes

- In `Algorithms/RecursiveAlg.tex` (``),
  `Min_Num_Colors` uses $\lfloor \frac{k-p}{2} \rfloor - s$ in place of
  $\alpha - s = \lfloor \frac{k+p}{2} \rfloor - s$ at $d = 1$ and omits the odd-parity
  $|C(d - 1, \alpha, \beta)|$ term; `recMinColorsRepaired` provides the sharp repair (see
  `README.md#formalization-notes` and `erratum_algRecMin_printed`).
-/

public section

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2106_01275

section OddCliqueCardinalityAndUnifiedLowerBound

private lemma card_oddCliqueS_succ {m : ℕ} (hm : 0 < m) {p α β : ℕ} (hpba : p + β = α) :
    (oddCliqueS (m + 1) (Nat.zero_lt_succ m) p α β).card =
      ((evenClique m α β).filter fun v ↦ intL1Norm v ≤ β).card := by
  let hd : 0 < m + 1 := Nat.zero_lt_succ m
  have h1lt : 1 < m + 1 := Nat.succ_lt_succ hm
  refine Finset.card_bij (fun x _ ↦ Fin.tail x) (fun x hx ↦ ?_)
    (fun x hx y hy hxy ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_oddCliqueS hd, intL1Norm_eq_natAbs_add_tailL1Norm hd, tailL1Norm_eq_intL1Norm_tail]
      at hx
    rw [Finset.mem_filter, mem_evenClique]
    have hsec : (Fin.tail x) ⟨0, hm⟩ = secondCoord (m + 1) x := by
      simp [secondCoord_of_one_lt h1lt, Fin.tail]
    have htail2 : tailL1Norm (Fin.tail x) ≤ intL1Norm (Fin.tail x) := by
      rw [intL1Norm_eq_natAbs_add_tailL1Norm hm]; omega
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rw [mem_oddCliqueS hd, intL1Norm_eq_natAbs_add_tailL1Norm hd, tailL1Norm_eq_intL1Norm_tail]
      at hx hy
    have hnorm : intL1Norm (Fin.tail x) = intL1Norm (Fin.tail y) := congrArg intL1Norm hxy
    have hx0 : x ⟨0, hd⟩ = y ⟨0, hd⟩ := by omega
    ext i
    cases i using Fin.cases with
    | zero => exact hx0
    | succ j => exact congrArg (fun f : Fin m → ℤ ↦ f j) hxy
  · rw [Finset.mem_filter, mem_evenClique] at hv
    refine ⟨Fin.cons ((α : ℤ) + 1 - intL1Norm v) v, ?_, Fin.tail_cons _ _⟩
    rw [mem_oddCliqueS hd, intL1Norm_eq_natAbs_add_tailL1Norm hd, tailL1Norm_cons]
    have hi₀le : (v ⟨0, hm⟩).natAbs ≤ intL1Norm v := by
      rw [intL1Norm_eq_natAbs_add_tailL1Norm hm]; omega
    have hsec : secondCoord (m + 1) (Fin.cons ((α : ℤ) + 1 - intL1Norm v) v) = v ⟨0, hm⟩ := by
      rw [secondCoord_of_one_lt h1lt]; exact @Fin.cons_succ m (fun _ ↦ ℤ) _ v ⟨0, hm⟩
    have h0 : (Fin.cons ((α : ℤ) + 1 - intL1Norm v) v : Fin (m + 1) → ℤ) ⟨0, hd⟩ =
        (α : ℤ) + 1 - intL1Norm v := rfl
    rw [hsec, h0]
    exact ⟨by omega, by omega, by omega, by omega⟩

private def oddCliqueTBij (m p β : ℕ) (hm : 0 < m) (x : Fin (m + 1) → ℤ) : Fin m → ℤ :=
  let s : ℕ := tailL1Norm (Fin.tail x)
  let t : ℕ := if 0 < x ⟨0, Nat.zero_lt_succ m⟩ then (p - x ⟨0, Nat.zero_lt_succ m⟩).toNat
    else (x ⟨0, Nat.zero_lt_succ m⟩ + p - 1).toNat
  let v₀ : ℤ := if 0 < x ⟨0, Nat.zero_lt_succ m⟩ then ((β + 1 - s + t : ℕ) : ℤ)
    else -(((β + 1 - s + t : ℕ) : ℤ))
  Function.update (Fin.tail x) ⟨0, hm⟩ v₀

private lemma card_oddCliqueT_succ {m : ℕ} (hm : 0 < m) {p α β : ℕ} (hpba : p + β = α) :
    (oddCliqueT (m + 1) (Nat.zero_lt_succ m) p α β).card =
      ((evenClique m α β).filter fun v ↦ ¬(intL1Norm v ≤ β)).card := by
  let hd : 0 < m + 1 := Nat.zero_lt_succ m
  have h1lt : 1 < m + 1 := Nat.succ_lt_succ hm
  refine Finset.card_bij (fun x _ ↦ oddCliqueTBij m p β hm x) (fun x hx ↦ ?_)
    (fun x hx y hy hxy ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_oddCliqueT hd hpba, tailL1Norm_eq_intL1Norm_tail] at hx
    rw [Finset.mem_filter, mem_evenClique]
    have hsec : (Fin.tail x) ⟨0, hm⟩ = secondCoord (m + 1) x := by
      simp [secondCoord_of_one_lt h1lt, Fin.tail]
    have htail_eq : intL1Norm (Fin.tail x) =
        ((Fin.tail x) ⟨0, hm⟩).natAbs + tailL1Norm (Fin.tail x) :=
      intL1Norm_eq_natAbs_add_tailL1Norm hm (Fin.tail x)
    set s : ℕ := tailL1Norm (Fin.tail x)
    have hsle : s ≤ β := by omega
    set t : ℕ := if 0 < x ⟨0, hd⟩ then (p - x ⟨0, hd⟩).toNat else (x ⟨0, hd⟩ + p - 1).toNat
    have htle : t ≤ p - 1 := by
      by_cases hpos : 0 < x ⟨0, hd⟩ <;> simp only [t, hpos, ↓reduceIte] <;> omega
    set v₀ : ℤ := if 0 < x ⟨0, hd⟩ then ((β + 1 - s + t : ℕ) : ℤ)
      else -(((β + 1 - s + t : ℕ) : ℤ))
    have hv₀abs : v₀.natAbs = β + 1 - s + t := by
      by_cases hpos : 0 < x ⟨0, hd⟩
      · simp only [v₀, hpos, ↓reduceIte]; exact Int.natAbs_natCast _
      · simp only [v₀, hpos, ↓reduceIte, Int.natAbs_neg]; exact Int.natAbs_natCast _
    have hupd_tail : tailL1Norm (oddCliqueTBij m p β hm x) = s :=
      tailL1Norm_update_zero hm (Fin.tail x) v₀
    have hv₀_eval : oddCliqueTBij m p β hm x ⟨0, hm⟩ = v₀ := by simp [oddCliqueTBij, v₀, t, s]
    rw [intL1Norm_eq_natAbs_add_tailL1Norm hm, hv₀_eval, hupd_tail, hv₀abs]
    refine ⟨⟨by omega, hsle⟩, ?_⟩
    omega
  · rw [mem_oddCliqueT hd hpba, tailL1Norm_eq_intL1Norm_tail] at hx hy
    have hxsec : (Fin.tail x) ⟨0, hm⟩ = secondCoord (m + 1) x := by
      simp [secondCoord_of_one_lt h1lt, Fin.tail]
    have hysec : (Fin.tail y) ⟨0, hm⟩ = secondCoord (m + 1) y := by
      simp [secondCoord_of_one_lt h1lt, Fin.tail]
    have hx1 := intL1Norm_eq_natAbs_add_tailL1Norm hm (Fin.tail x)
    have hy1 := intL1Norm_eq_natAbs_add_tailL1Norm hm (Fin.tail y)
    have hs_eq : tailL1Norm (Fin.tail x) = tailL1Norm (Fin.tail y) := by
      have hu := congrArg tailL1Norm hxy
      simpa [oddCliqueTBij] using hu
    have h0_eq : oddCliqueTBij m p β hm x ⟨0, hm⟩ = oddCliqueTBij m p β hm y ⟨0, hm⟩ :=
      congrArg (fun f : Fin m → ℤ ↦ f ⟨0, hm⟩) hxy
    simp only [oddCliqueTBij, Function.update_self] at h0_eq
    have hx0 : x ⟨0, hd⟩ = y ⟨0, hd⟩ := by
      by_cases hxp : 0 < x ⟨0, hd⟩ <;> by_cases hyp : 0 < y ⟨0, hd⟩ <;>
        simp only [hxp, hyp, ↓reduceIte] at h0_eq <;> omega
    have htail_full : Fin.tail x = Fin.tail y := by
      ext j
      by_cases hj : j = ⟨0, hm⟩
      · subst hj; omega
      · have hj' := congrArg (fun f : Fin m → ℤ ↦ f j) hxy
        simp only [oddCliqueTBij, Function.update_of_ne hj] at hj'
        exact hj'
    ext i
    cases i using Fin.cases with
    | zero => exact hx0
    | succ j => exact congrArg (fun f : Fin m → ℤ ↦ f j) htail_full
  · rw [Finset.mem_filter, mem_evenClique] at hv
    obtain ⟨hv_norm, hv_tail⟩ := hv.1
    have hvgt : β + 1 ≤ intL1Norm v := by omega
    set s : ℕ := tailL1Norm v
    have hsle : s ≤ β := hv_tail
    have hnormv : intL1Norm v = (v ⟨0, hm⟩).natAbs + s := intL1Norm_eq_natAbs_add_tailL1Norm hm v
    set t : ℕ := (v ⟨0, hm⟩).natAbs - (β + 1 - s)
    have htle : t ≤ p - 1 := by omega
    have hppos : 0 < p := by omega
    set x₀ : ℤ := if 0 < v ⟨0, hm⟩ then (p : ℤ) - t else -((p : ℤ) - 1) + t
    let v' : Fin m → ℤ := Function.update v ⟨0, hm⟩ ((β : ℤ) + 1 - s)
    let x : Fin (m + 1) → ℤ := Fin.cons x₀ v'
    have htx : Fin.tail x = v' := rfl
    have hx0_eval : x ⟨0, hd⟩ = x₀ := rfl
    have hv'0 : v' ⟨0, hm⟩ = (β : ℤ) + 1 - s := Function.update_self ⟨0, hm⟩ ((β : ℤ) + 1 - s) v
    have hupd_tail : tailL1Norm v' = s := tailL1Norm_update_zero hm v ((β : ℤ) + 1 - s)
    have hxT : x ∈ oddCliqueT (m + 1) hd p α β := by
      rw [mem_oddCliqueT hd hpba, tailL1Norm_eq_intL1Norm_tail, htx, hx0_eval]
      have hsec : secondCoord (m + 1) x = (β : ℤ) + 1 - s := by
        rw [secondCoord_of_one_lt h1lt]; exact hv'0
      have hnormv' : intL1Norm v' = β + 1 := by
        rw [intL1Norm_eq_natAbs_add_tailL1Norm hm, hv'0, hupd_tail]
        omega
      rw [hsec, hnormv']
      refine ⟨?_, ?_, by omega, by omega, rfl⟩ <;>
        by_cases hpos : 0 < v ⟨0, hm⟩ <;> simp only [x₀, hpos, ↓reduceIte] <;> omega
    refine ⟨x, hxT, ?_⟩
    ext j
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      simp only [oddCliqueTBij, htx, hx0_eval, hupd_tail, Function.update_self]
      by_cases hpos : 0 < v ⟨0, hm⟩
      · have hx0pos : 0 < x₀ := by simp only [x₀, hpos, ↓reduceIte]; omega
        simp only [hx0pos, ↓reduceIte]
        simp only [x₀, hpos, ↓reduceIte]
        omega
      · have hx0le : ¬(0 < x₀) := by simp only [x₀, hpos, ↓reduceIte]; omega
        simp only [hx0le, ↓reduceIte]
        simp only [x₀, hpos, ↓reduceIte]
        omega
    · simp only [oddCliqueTBij, htx, Function.update_of_ne hj, v']

/-- Exact cardinality of `oddClique d hd p k`: when $p < k$ and $k + p$ is odd,
$|C'| = |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$. -/
theorem card_oddClique {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : p < k) (hodd : Odd (k + p)) :
    (oddClique d hd p k).card =
      (evenClique d ((k + p) / 2) ((k - p) / 2)).card +
        (evenClique (d - 1) ((k + p) / 2) ((k - p) / 2)).card := by
  obtain ⟨r, hr⟩ := hodd
  let α : ℕ := (k + p) / 2
  let β : ℕ := (k - p) / 2
  have hpba : p + β = α := by omega
  have hdisj : Disjoint (evenClique d α β) (oddCliqueT d hd p α β ∪ oddCliqueS d hd p α β) := by
    rw [Finset.disjoint_left]
    intro x hxC hxTS
    rw [mem_evenClique] at hxC
    rw [Finset.mem_union] at hxTS
    rcases hxTS with hxT | hxS
    · rw [mem_oddCliqueT hd hpba] at hxT; omega
    · rw [mem_oddCliqueS hd] at hxS; omega
  rw [oddClique_def, Finset.union_assoc, Finset.card_union_of_disjoint hdisj]
  congr 1
  have hdisjTS : Disjoint (oddCliqueT d hd p α β) (oddCliqueS d hd p α β) := by
    rw [Finset.disjoint_left]
    intro x hxT hxS
    rw [mem_oddCliqueT hd hpba] at hxT
    rw [mem_oddCliqueS hd] at hxS
    omega
  rw [Finset.card_union_of_disjoint hdisjTS, add_comm]
  by_cases h2 : 1 < d
  · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd) with ⟨m, rfl⟩
    have hm : 0 < m := Nat.succ_lt_succ_iff.1 h2
    rw [card_oddCliqueS_succ hm hpba, card_oddCliqueT_succ hm hpba]
    exact Finset.card_filter_add_card_filter_not _
  · have hd1 : d = 1 := by omega
    subst hd1
    have hT0 : oddCliqueT 1 hd p α β = ∅ := by
      ext x
      rw [mem_oddCliqueT hd hpba, secondCoord_of_le_one le_rfl]
      simp only [Finset.notMem_empty, iff_false]
      omega
    have hS1 : oddCliqueS 1 hd p α β = {intAxisPoint 1 ⟨0, hd⟩ ((α : ℤ) + 1)} := by
      ext x
      rw [mem_oddCliqueS hd, Finset.mem_singleton, secondCoord_of_le_one le_rfl,
        intL1Norm_eq_natAbs_add_tailL1Norm hd]
      have htail0 : tailL1Norm x = 0 := by
        rw [tailL1Norm_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hj0 : j.1 = 0 := by omega
          simp only [hj0, ↓reduceIte]
      rw [htail0, add_zero]
      constructor
      · intro hx
        ext j
        obtain rfl : j = ⟨0, hd⟩ := Fin.ext (by omega)
        simp only [intAxisPoint_apply, ↓reduceIte]
        omega
      · rintro rfl
        simp only [intAxisPoint_apply, ↓reduceIte]
        omega
    rw [hS1, hT0, Finset.card_singleton, Finset.card_empty, add_zero, Nat.sub_self,
      card_evenClique_zero_dim]

/-- Unified chromatic lower bound $col_{\mathrm{lb}}(d, p, k)$ combining the $p = k$, $p > k$,
even-$(k+p)$, and odd-$(k+p)$ clique bounds. -/
def dispColorLowerBound (d p k : ℕ) : ℕ :=
  if p = k then 2 * k + 1
  else if k < p then ceilDivNat (2 * p) (p - k)
  else if Even (k + p) then (evenClique d ((k + p) / 2) ((k - p) / 2)).card
  else (evenClique d ((k + p) / 2) ((k - p) / 2)).card +
    (evenClique (d - 1) ((k + p) / 2) ((k - p) / 2)).card

/-- Definitional unfolding of `dispColorLowerBound`. -/
lemma dispColorLowerBound_def (d p k : ℕ) :
    dispColorLowerBound d p k =
      if p = k then 2 * k + 1
      else if k < p then ceilDivNat (2 * p) (p - k)
      else if Even (k + p) then (evenClique d ((k + p) / 2) ((k - p) / 2)).card
      else (evenClique d ((k + p) / 2) ((k - p) / 2)).card +
        (evenClique (d - 1) ((k + p) / 2) ((k - p) / 2)).card := by rfl

/-- Chromatic lower bound on $\mathbb{Z}^d_\infty$: for all $d \ge 1$ and $p, k \in \mathbb{N}$,
`dispColorLowerBound d p k ≤ dispChromaticNum d hd p k`. -/
theorem dispColorLowerBound_le_dispChromaticNum {d : ℕ} (hd : 0 < d) (p k : ℕ) :
    dispColorLowerBound d p k ≤ dispChromaticNum d hd p k := by
  rw [dispColorLowerBound_def]
  split_ifs with h1 h2 h3
  · rw [dispChromaticNum_eq_of_eq hd h1]
  · rw [dispChromaticNum_eq_of_lt hd h2]
  · have hpk : p < k := by omega
    exact card_le_dispChromaticNum_of_clique hd _
      (fun x hx y hy ↦ evenClique_isClique hd hpk h3 y hy x hx)
  · have hpk : p < k := by omega
    have hodd : Odd (k + p) := Nat.not_even_iff_odd.1 h3
    rw [← card_oddClique hd hpk hodd]
    exact card_le_dispChromaticNum_of_clique hd _
      (fun x hx y hy ↦ oddClique_isClique hd hpk hodd y hy x hx)

/-- Toroidal chromatic lower bound: on any torus $T$ avoiding wraparound ($T_0 > 2(p + k)$ and
$T_i > 2k$ for $i > 0$), `dispColorLowerBound d p k` bounds the chromatic number of
`torusDispGraph T (torusProj T (dispAxisVec d hd p)) k` from below. -/
theorem dispColorLowerBound_le_chromaticNumber_torus {d : ℕ} (hd : 0 < d) (T : Fin d → ℕ)
    [∀ i, NeZero (T i)] (p k : ℕ) (hT0 : 2 * (p + k) < T ⟨0, hd⟩)
    (hTi : ∀ i : Fin d, i ≠ ⟨0, hd⟩ → 2 * k < T i) :
    (dispColorLowerBound d p k : ℕ∞) ≤
      (torusDispGraph T (torusProj T (dispAxisVec d hd p)) k).chromaticNumber := by
  refine (Nat.cast_le.2 (dispColorLowerBound_le_dispChromaticNum hd p k)).trans ?_
  rw [← chromaticNumber_dispGraph_eq]
  exact chromaticNumber_dispGraph_le_torusDispGraph hd T p k hT0 hTi

private lemma evenClique_diag_eq_intL1Ball (m r : ℕ) :
    evenClique m r r = intL1Ball (0 : Fin m → ℤ) r := by
  ext x
  rw [mem_evenClique, mem_intL1Ball, intL1Dist_zero_left]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [intL1Norm_eq_natAbs_add_tailL1Norm (Nat.pos_of_ne_zero hm)]
    omega

/-- Specialization of `dispColorLowerBound` to zero displacement $p = 0$ in terms of $\ell_1$ ball
cardinalities. -/
theorem dispColorLowerBound_zero_disp (d k : ℕ) :
    dispColorLowerBound d 0 k =
      if Even k then (intL1Ball (0 : Fin d → ℤ) (k / 2)).card
      else (intL1Ball (0 : Fin d → ℤ) (k / 2)).card +
        (intL1Ball (0 : Fin (d - 1) → ℤ) (k / 2)).card := by
  rw [dispColorLowerBound_def]
  rcases eq_or_ne 0 k with rfl | hk0
  · simp [intL1Ball_zero]
  · have h0ne : ¬((0 : ℕ) = k) := hk0
    have hk0' : ¬(k < 0) := Nat.not_lt_zero k
    simp only [h0ne, ↓reduceIte, hk0', add_zero, tsub_zero, evenClique_diag_eq_intL1Ball]

end OddCliqueCardinalityAndUnifiedLowerBound

section ClosedFormCliquePolynomials

private lemma sum_intL1Ball_succ (m r : ℕ) (f : (Fin (m + 1) → ℤ) → ℤ) :
    (∑ x ∈ intL1Ball (0 : Fin (m + 1) → ℤ) r, f x) =
      ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        ∑ u ∈ intL1Ball (0 : Fin m → ℤ) (r - j.natAbs), f (Fin.cons j u) := by
  have heq : intL1Ball (0 : Fin (m + 1) → ℤ) r =
      (Finset.Icc (-(r : ℤ)) (r : ℤ)).biUnion fun j ↦
        (intL1Ball (0 : Fin m → ℤ) (r - j.natAbs)).image (Fin.cons j) := by
    ext x
    rw [mem_intL1Ball, intL1Dist_zero_left,
      intL1Norm_eq_natAbs_add_tailL1Norm (Nat.zero_lt_succ m),
      tailL1Norm_eq_intL1Norm_tail, Finset.mem_biUnion]
    have hx0 : x ⟨0, Nat.zero_lt_succ m⟩ = x 0 := rfl
    rw [hx0]
    constructor
    · intro hx
      refine ⟨x 0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_image.2
        ⟨Fin.tail x, mem_intL1Ball.2 (by rw [intL1Dist_zero_left]; omega), Fin.cons_self_tail x⟩⟩
    · rintro ⟨j, hj, hx⟩
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [mem_intL1Ball, intL1Dist_zero_left] at hu
      simp only [Fin.cons_zero, Fin.tail_cons]
      omega
  rw [heq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_image fun u₁ _ u₂ _ h ↦ by simpa using congrArg Fin.tail h
  · intro j₁ _ j₂ _ hj
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨u₁, _, rfl⟩ := hx₁
    obtain ⟨u₂, _, hu₂⟩ := hx₂
    exact hj (congrArg (fun g : Fin (m + 1) → ℤ ↦ g 0) hu₂).symm

private lemma card_intL1Ball_succ (m r : ℕ) :
    ((intL1Ball (0 : Fin (m + 1) → ℤ) r).card : ℤ) =
      ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        ((intL1Ball (0 : Fin m → ℤ) (r - j.natAbs)).card : ℤ) := by
  simpa using sum_intL1Ball_succ m r (fun _ ↦ (1 : ℤ))

private lemma sum_Icc_succ_split (r : ℕ) (g : ℤ → ℤ) :
    (∑ j ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ), g j) =
      g (-((r + 1 : ℕ) : ℤ)) + g ((r + 1 : ℕ) : ℤ) +
        ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), g j := by
  have hsplit : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
      insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ)
        (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  ring

private lemma card_intL1Ball_one (r : ℕ) :
    ((intL1Ball (0 : Fin 1 → ℤ) r).card : ℤ) = 2 * r + 1 := by
  rw [card_intL1Ball_succ 0 r]
  have h0 : ∀ j : ℤ, ((intL1Ball (0 : Fin 0 → ℤ) (r - j.natAbs)).card : ℤ) = 1 := fun j ↦ by
    have heq : intL1Ball (0 : Fin 0 → ℤ) (r - j.natAbs) = {0} := by
      ext u
      have hu : u = 0 := funext fun i ↦ Fin.elim0 i
      subst hu
      simp
    rw [heq, Finset.card_singleton]
    rfl
  simp_rw [h0, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  omega

private lemma card_intL1Ball_two (r : ℕ) :
    ((intL1Ball (0 : Fin 2 → ℤ) r).card : ℤ) = 2 * (r : ℤ) ^ 2 + 2 * r + 1 := by
  induction r with
  | zero => simp [intL1Ball_zero]
  | succ r ih =>
    rw [card_intL1Ball_succ 1 (r + 1), sum_Icc_succ_split]
    have h0a : (r + 1 - (-((r + 1 : ℕ) : ℤ)).natAbs) = 0 := by omega
    have h0b : (r + 1 - ((r + 1 : ℕ) : ℤ).natAbs) = 0 := by omega
    rw [h0a, h0b, intL1Ball_zero, Finset.card_singleton]
    have hshift : (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        ((intL1Ball (0 : Fin 1 → ℤ) (r + 1 - j.natAbs)).card : ℤ)) =
        (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          ((intL1Ball (0 : Fin 1 → ℤ) (r - j.natAbs)).card : ℤ)) +
        ∑ _j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [card_intL1Ball_one, card_intL1Ball_one]
      have heq : ((r + 1 - j.natAbs : ℕ) : ℤ) = ((r - j.natAbs : ℕ) : ℤ) + 1 := by omega
      rw [heq]; ring
    rw [hshift, ← card_intL1Ball_succ 1 r, ih]
    simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((r : ℤ) + 1 - -(r : ℤ)).toNat : ℤ) = 2 * r + 1 := by omega
    rw [hcard]
    push_cast
    ring

private lemma sum_Icc_natAbs (r : ℕ) :
    (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (j.natAbs : ℤ)) = (r : ℤ) * (r + 1) := by
  induction r with
  | zero => simp
  | succ s ih =>
    rw [sum_Icc_succ_split, ih]
    have ha1 : (-((s + 1 : ℕ) : ℤ)).natAbs = s + 1 := by omega
    have ha2 : ((s + 1 : ℕ) : ℤ).natAbs = s + 1 := by omega
    rw [ha1, ha2]
    push_cast
    ring

private lemma card_intL1Ball_three (r : ℕ) :
    3 * ((intL1Ball (0 : Fin 3 → ℤ) r).card : ℤ) =
      4 * (r : ℤ) ^ 3 + 6 * r ^ 2 + 8 * r + 3 := by
  induction r with
  | zero => simp [intL1Ball_zero]
  | succ r ih =>
    rw [card_intL1Ball_succ 2 (r + 1), sum_Icc_succ_split]
    have h0a : (r + 1 - (-((r + 1 : ℕ) : ℤ)).natAbs) = 0 := by omega
    have h0b : (r + 1 - ((r + 1 : ℕ) : ℤ).natAbs) = 0 := by omega
    rw [h0a, h0b, intL1Ball_zero, Finset.card_singleton]
    have hshift : (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        ((intL1Ball (0 : Fin 2 → ℤ) (r + 1 - j.natAbs)).card : ℤ)) =
        (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          ((intL1Ball (0 : Fin 2 → ℤ) (r - j.natAbs)).card : ℤ)) +
        ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (4 * (r : ℤ) - 4 * j.natAbs + 4) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [card_intL1Ball_two, card_intL1Ball_two]
      have heq : ((r + 1 - j.natAbs : ℕ) : ℤ) = ((r - j.natAbs : ℕ) : ℤ) + 1 := by omega
      have hsub : ((r - j.natAbs : ℕ) : ℤ) = (r : ℤ) - j.natAbs := by omega
      rw [heq, hsub]; ring
    have hsum_lin : (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (4 * (r : ℤ) - 4 * j.natAbs + 4)) =
        (4 * (r : ℤ) + 4) * (2 * r + 1) - 4 * (r * (r + 1)) := by
      have hrew : (∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (4 * (r : ℤ) - 4 * j.natAbs + 4)) =
          (∑ _j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (4 * (r : ℤ) + 4)) -
          4 * ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (j.natAbs : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew, sum_Icc_natAbs]
      simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have hcard : (((r : ℤ) + 1 - -(r : ℤ)).toNat : ℤ) = 2 * r + 1 := by omega
      rw [hcard]
      ring
    rw [hshift, ← card_intL1Ball_succ 2 r, hsum_lin]
    push_cast
    linear_combination ih

private lemma card_evenClique_succ (m : ℕ) {α β : ℕ} (hba : β ≤ α) :
    ((evenClique (m + 1) α β).card : ℤ) =
      ∑ u ∈ intL1Ball (0 : Fin m → ℤ) β, (2 * (α : ℤ) - 2 * intL1Norm u + 1) := by
  have heq : evenClique (m + 1) α β =
      (intL1Ball (0 : Fin m → ℤ) β).biUnion fun u ↦
        (Finset.Icc (-((α - intL1Norm u : ℕ) : ℤ)) ((α - intL1Norm u : ℕ) : ℤ)).image
          (fun x₀ ↦ Fin.cons x₀ u) := by
    ext x
    rw [mem_evenClique, intL1Norm_eq_natAbs_add_tailL1Norm (Nat.zero_lt_succ m),
      tailL1Norm_eq_intL1Norm_tail, Finset.mem_biUnion]
    have hx0 : x ⟨0, Nat.zero_lt_succ m⟩ = x 0 := rfl
    rw [hx0]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨Fin.tail x, mem_intL1Ball.2 (by rw [intL1Dist_zero_left]; exact hx2),
        Finset.mem_image.2 ⟨x 0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Fin.cons_self_tail x⟩⟩
    · rintro ⟨u, hu, hx⟩
      rw [mem_intL1Ball, intL1Dist_zero_left] at hu
      rw [Finset.mem_image] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      rw [Finset.mem_Icc] at hx₀
      simp only [Fin.cons_zero, Fin.tail_cons]
      omega
  rw [heq, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [mem_intL1Ball, intL1Dist_zero_left] at hu
    rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg (fun f : Fin (m + 1) → ℤ ↦ f 0) h),
      Int.card_Icc]
    have hle : intL1Norm u ≤ α := hu.trans hba
    omega
  · intro u₁ _ u₂ _ hu
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := hx₁
    obtain ⟨a₂, _, ha₂⟩ := hx₂
    exact hu (by simpa using (congrArg Fin.tail ha₂).symm)

private lemma sum_clique_slice (m β : ℕ) (α : ℤ) :
    (∑ u ∈ intL1Ball (0 : Fin m → ℤ) β, (2 * α - 2 * (intL1Norm u : ℤ) + 1)) =
      (2 * α + 1) * ((intL1Ball (0 : Fin m → ℤ) β).card : ℤ) -
      2 * ∑ u ∈ intL1Ball (0 : Fin m → ℤ) β, (intL1Norm u : ℤ) := by
  have h1 : (∑ u ∈ intL1Ball (0 : Fin m → ℤ) β, (2 * α - 2 * (intL1Norm u : ℤ) + 1)) =
      (∑ _u ∈ intL1Ball (0 : Fin m → ℤ) β, (2 * α + 1)) -
      ∑ u ∈ intL1Ball (0 : Fin m → ℤ) β, 2 * (intL1Norm u : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 * α + 1), Finset.mul_sum]

/-- Closed-form clique size in dimension $d = 1$: $|C(1, \alpha, \beta)| = 2\alpha + 1$. -/
theorem card_evenClique_one (α β : ℕ) :
    ((evenClique 1 α β).card : ℤ) = 2 * α + 1 := by
  have heq : evenClique 1 α β = intL1Ball (0 : Fin 1 → ℤ) α := by
    ext x
    rw [mem_evenClique, mem_intL1Ball, intL1Dist_zero_left]
    have htail : tailL1Norm x = 0 := by
      rw [tailL1Norm_def]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    rw [htail]
    simp
  rw [heq, card_intL1Ball_one]

/-- Closed-form clique size in dimension $d = 2$: for $\beta \le \alpha$,
$|C(2, \alpha, \beta)| = -2\beta^2 + 4\alpha\beta + 2\alpha + 1$. -/
theorem card_evenClique_two {α β : ℕ} (hba : β ≤ α) :
    ((evenClique 2 α β).card : ℤ) =
      -2 * (β : ℤ) ^ 2 + 4 * α * β + 2 * α + 1 := by
  rw [card_evenClique_succ 1 hba]
  have hnorm1 : (∑ u ∈ intL1Ball (0 : Fin 1 → ℤ) β, (intL1Norm u : ℤ)) =
      (β : ℤ) * (β + 1) := by
    rw [sum_intL1Ball_succ 0 β (fun x ↦ (intL1Norm x : ℤ))]
    have hterm : ∀ j : ℤ, (∑ u ∈ intL1Ball (0 : Fin 0 → ℤ) (β - j.natAbs),
        (intL1Norm (Fin.cons j u) : ℤ)) = (j.natAbs : ℤ) := fun j ↦ by
      have heq : intL1Ball (0 : Fin 0 → ℤ) (β - j.natAbs) = {0} := by
        ext u
        have hu : u = 0 := funext fun i ↦ Fin.elim0 i
        subst hu
        simp
      rw [heq, Finset.sum_singleton, intL1Norm_eq_natAbs_add_tailL1Norm (Nat.zero_lt_succ 0),
        tailL1Norm_cons]
      simp [intL1Norm_def]
    simp_rw [hterm]
    exact sum_Icc_natAbs β
  rw [sum_clique_slice 1 β (α : ℤ), card_intL1Ball_one, hnorm1]
  ring

private lemma sum_intL1Norm_intL1Ball_step (m r : ℕ) :
    (∑ u ∈ intL1Ball (0 : Fin m → ℤ) (r + 1), (intL1Norm u : ℤ)) =
      (∑ u ∈ intL1Ball (0 : Fin m → ℤ) r, (intL1Norm u : ℤ)) +
        (((intL1Ball (0 : Fin m → ℤ) (r + 1)).card : ℤ) -
          ((intL1Ball (0 : Fin m → ℤ) r).card : ℤ)) * (r + 1) := by
  have hdisj : Disjoint (intL1Ball (0 : Fin m → ℤ) r)
      (intL1Sphere (0 : Fin m → ℤ) (r + 1)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_intL1Ball, intL1Dist_zero_left] at h1
    rw [mem_intL1Sphere, intL1Dist_zero_left] at h2
    omega
  have hunion : intL1Ball (0 : Fin m → ℤ) (r + 1) =
      intL1Ball (0 : Fin m → ℤ) r ∪ intL1Sphere (0 : Fin m → ℤ) (r + 1) := by
    ext u
    rw [Finset.mem_union, mem_intL1Ball, mem_intL1Ball, mem_intL1Sphere]
    simp_rw [intL1Dist_zero_left]
    omega
  have hs_sum : (∑ u ∈ intL1Sphere (0 : Fin m → ℤ) (r + 1), (intL1Norm u : ℤ)) =
      ((intL1Sphere (0 : Fin m → ℤ) (r + 1)).card : ℤ) * (r + 1) := by
    have hcon : ∀ u ∈ intL1Sphere (0 : Fin m → ℤ) (r + 1),
        (intL1Norm u : ℤ) = ((r + 1 : ℕ) : ℤ) := fun u hu ↦ by
      rw [mem_intL1Sphere, intL1Dist_zero_left] at hu
      exact_mod_cast hu
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hcard_s : ((intL1Sphere (0 : Fin m → ℤ) (r + 1)).card : ℤ) =
      ((intL1Ball (0 : Fin m → ℤ) (r + 1)).card : ℤ) -
        ((intL1Ball (0 : Fin m → ℤ) r).card : ℤ) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    push_cast
    omega
  conv_lhs => rw [hunion, Finset.sum_union hdisj]
  rw [hs_sum, hcard_s]

private lemma sum_intL1Norm_intL1Ball_two (r : ℕ) :
    3 * (∑ u ∈ intL1Ball (0 : Fin 2 → ℤ) r, (intL1Norm u : ℤ)) =
      2 * (r : ℤ) * (r + 1) * (2 * r + 1) := by
  induction r with
  | zero => simp [intL1Ball_zero]
  | succ r ih =>
    have hstep := sum_intL1Norm_intL1Ball_step 2 r
    have h1 := card_intL1Ball_two (r + 1)
    have h2 := card_intL1Ball_two r
    have hsphere : ((intL1Ball (0 : Fin 2 → ℤ) (r + 1)).card : ℤ) -
        ((intL1Ball (0 : Fin 2 → ℤ) r).card : ℤ) = 4 * (r : ℤ) + 4 := by
      push_cast at h1 h2
      linear_combination h1 - h2
    rw [hstep, hsphere]
    push_cast
    linear_combination ih

private lemma sum_intL1Norm_intL1Ball_three (r : ℕ) :
    (∑ u ∈ intL1Ball (0 : Fin 3 → ℤ) r, (intL1Norm u : ℤ)) =
      (r : ℤ) * (r + 1) * (r ^ 2 + r + 1) := by
  induction r with
  | zero => simp [intL1Ball_zero]
  | succ r ih =>
    have hstep := sum_intL1Norm_intL1Ball_step 3 r
    have h1 := card_intL1Ball_three (r + 1)
    have h2 := card_intL1Ball_three r
    have hsphere : ((intL1Ball (0 : Fin 3 → ℤ) (r + 1)).card : ℤ) -
        ((intL1Ball (0 : Fin 3 → ℤ) r).card : ℤ) = 4 * (r + 1 : ℤ) ^ 2 + 2 := by
      have hdiff : 3 * (((intL1Ball (0 : Fin 3 → ℤ) (r + 1)).card : ℤ) -
          ((intL1Ball (0 : Fin 3 → ℤ) r).card : ℤ)) = 3 * (4 * (r + 1 : ℤ) ^ 2 + 2) := by
        push_cast at h1 h2
        linear_combination h1 - h2
      omega
    rw [hstep, hsphere]
    push_cast
    linear_combination ih

/-- Closed-form clique size in dimension $d = 3$ (integer form): for $\beta \le \alpha$,
$3 |C(3, \alpha, \beta)| =
  -8\beta^3 + (12\alpha - 6)\beta^2 + (12\alpha + 2)\beta + 6\alpha + 3$. -/
theorem card_evenClique_three {α β : ℕ} (hba : β ≤ α) :
    3 * ((evenClique 3 α β).card : ℤ) =
      -8 * (β : ℤ) ^ 3 + (12 * α - 6) * β ^ 2 + (12 * α + 2) * β + 6 * α + 3 := by
  rw [card_evenClique_succ 2 hba]
  have hsum := sum_clique_slice 2 β (α : ℤ)
  linear_combination 3 * hsum + 3 * (2 * (α : ℤ) + 1) * card_intL1Ball_two β -
    2 * sum_intL1Norm_intL1Ball_two β

/-- Closed-form clique size in dimension $d = 3$ (exact rational form): for $\beta \le \alpha$,
$|C(3, \alpha, \beta)| = -\frac{8}{3}\beta^3 + (4\alpha - 2)\beta^2 +
(4\alpha + \frac{2}{3})\beta + 2\alpha + 1$. -/
theorem card_evenClique_three_rat {α β : ℕ} (hba : β ≤ α) :
    ((evenClique 3 α β).card : ℚ) =
      -(8 / 3 : ℚ) * (β : ℚ) ^ 3 + (4 * α - 2) * β ^ 2 + (4 * α + 2 / 3) * β + 2 * α + 1 := by
  have h : (3 : ℚ) * ((evenClique 3 α β).card : ℚ) =
      -8 * (β : ℚ) ^ 3 + (12 * α - 6) * β ^ 2 + (12 * α + 2) * β + 6 * α + 3 := by
    exact_mod_cast card_evenClique_three hba
  linear_combination (1 / 3 : ℚ) * h

/-- Closed-form clique size in dimension $d = 4$ (integer form): for $\beta \le \alpha$,
$3 |C(4, \alpha, \beta)| = 2(4\beta^3 + 6\beta^2 + 8\beta + 3)\alpha -
  6\beta^4 - 8\beta^3 - 6\beta^2 + 2\beta + 3$. -/
theorem card_evenClique_four {α β : ℕ} (hba : β ≤ α) :
    3 * ((evenClique 4 α β).card : ℤ) =
      2 * (4 * (β : ℤ) ^ 3 + 6 * β ^ 2 + 8 * β + 3) * α -
        6 * β ^ 4 - 8 * β ^ 3 - 6 * β ^ 2 + 2 * β + 3 := by
  rw [card_evenClique_succ 3 hba]
  have hsum := sum_clique_slice 3 β (α : ℤ)
  linear_combination 3 * hsum + (2 * (α : ℤ) + 1) * card_intL1Ball_three β -
    6 * sum_intL1Norm_intL1Ball_three β

/-- Closed-form clique size in dimension $d = 4$ (exact rational form): for $\beta \le \alpha$,
$|C(4, \alpha, \beta)| = \frac{1}{3}\bigl(2(4\beta^3 + 6\beta^2 + 8\beta + 3)\alpha -
6\beta^4 - 8\beta^3 - 6\beta^2 + 2\beta + 3\bigr)$. -/
theorem card_evenClique_four_rat {α β : ℕ} (hba : β ≤ α) :
    ((evenClique 4 α β).card : ℚ) =
      (1 / 3 : ℚ) * (2 * (4 * (β : ℚ) ^ 3 + 6 * β ^ 2 + 8 * β + 3) * α -
        6 * β ^ 4 - 8 * β ^ 3 - 6 * β ^ 2 + 2 * β + 3) := by
  have h : (3 : ℚ) * ((evenClique 4 α β).card : ℚ) =
      2 * (4 * (β : ℚ) ^ 3 + 6 * β ^ 2 + 8 * β + 3) * α -
        6 * β ^ 4 - 8 * β ^ 3 - 6 * β ^ 2 + 2 * β + 3 := by
    exact_mod_cast card_evenClique_four hba
  linear_combination (1 / 3 : ℚ) * h

end ClosedFormCliquePolynomials

section RecursiveAlgorithm

/-- Verbatim recursive color counter reproducing the printed `Min_Num_Colors` pseudocode. -/
@[expose]
def recMinColorsPrinted (k p s : ℕ) : ℕ → ℕ → ℕ
  | 0, minColors => minColors + 1
  | 1, minColors => minColors + 2 * ((k - p) / 2 - s) + 1
  | d + 2, minColors =>
    let b : ℤ := ((k - p) / 2 : ℕ) - s
    ((List.range (2 * b.toNat + 1)).map fun n : ℕ ↦ (n : ℤ) - b).foldl
      (fun acc i ↦ recMinColorsPrinted k p (s + i.natAbs) (d + 1) acc) minColors

/-- Repaired recursive clique counter returning $|C(d, \alpha, \beta)|$ for any dimension `d`,
outer coordinate budget `b` ($\beta$), and remaining $\ell_1$ budget `rem` ($\alpha$). -/
@[expose]
def recCliqueDim : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, _, rem => 2 * rem + 1
  | m + 2, b, rem =>
    ∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), recCliqueDim (m + 1) (b - j.natAbs) (rem - j.natAbs)

private lemma recCliqueDim_eq_card_evenClique (d b rem : ℕ) (hbm : d ≤ 1 ∨ b ≤ rem) :
    recCliqueDim d b rem = (evenClique d rem b).card := by
  induction d generalizing b rem with
  | zero => simp [recCliqueDim]
  | succ d ih =>
    cases d with
    | zero =>
      rw [recCliqueDim]
      have h := card_evenClique_one rem b
      exact Nat.cast_injective (by rw [h]; push_cast; ring)
    | succ m =>
      have hle : b ≤ rem := by
        rcases hbm with h1 | h2
        · omega
        · exact h2
      rw [recCliqueDim]
      have hsum : (∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
          recCliqueDim (m + 1) (b - j.natAbs) (rem - j.natAbs)) =
          ∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
            (evenClique (m + 1) (rem - j.natAbs) (b - j.natAbs)).card := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact ih (b - j.natAbs) (rem - j.natAbs) (Or.inr (by omega))
      rw [hsum]
      have hz : ((∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
          (evenClique (m + 1) (rem - j.natAbs) (b - j.natAbs)).card : ℕ) : ℤ) =
          ((evenClique (m + 2) rem b).card : ℤ) := by
        push_cast
        have hcon : ∀ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
            ((evenClique (m + 1) (rem - j.natAbs) (b - j.natAbs)).card : ℤ) =
            ∑ u ∈ intL1Ball (0 : Fin m → ℤ) (b - j.natAbs),
              (2 * ((rem - j.natAbs : ℕ) : ℤ) - 2 * intL1Norm u + 1) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact card_evenClique_succ m (by omega)
        rw [Finset.sum_congr rfl hcon, card_evenClique_succ (m + 1) hle,
          sum_intL1Ball_succ m b (fun x ↦ (2 * (rem : ℤ) - 2 * intL1Norm x + 1))]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [intL1Norm_eq_natAbs_add_tailL1Norm (Nat.zero_lt_succ m), tailL1Norm_cons]
        have h0 : (Fin.cons j u : Fin (m + 1) → ℤ) ⟨0, Nat.zero_lt_succ m⟩ = j := rfl
        rw [h0]
        omega
      exact Nat.cast_injective hz

/-- Repaired recursive lower-bound function returning $2k + 1$ for $p = k$,
$\lceil \frac{2k}{p - k} \rceil + 2$ for $p > k$, `recCliqueDim d β α` for even $k + p$, and
`recCliqueDim d β α + recCliqueDim (d - 1) β α` for odd $k + p$. -/
@[expose]
def recMinColorsRepaired (d p k : ℕ) : ℕ :=
  if p = k then 2 * k + 1
  else if k < p then ceilDivNat (2 * k) (p - k) + 2
  else
    let α : ℕ := (k + p) / 2
    let β : ℕ := (k - p) / 2
    if Even (k + p) then recCliqueDim d β α
    else recCliqueDim d β α + recCliqueDim (d - 1) β α

/-- Exact agreement of the repaired recursive algorithm `recMinColorsRepaired` with
`dispColorLowerBound` for all $d, p, k \in \mathbb{N}$. -/
theorem recMinColorsRepaired_eq_dispColorLowerBound (d p k : ℕ) :
    recMinColorsRepaired d p k = dispColorLowerBound d p k := by
  rw [recMinColorsRepaired, dispColorLowerBound_def]
  split_ifs with h1 h2 h3
  · rfl
  · exact (ceilDivNat_two_mul_eq h2).symm
  · have hpk : p < k := by omega
    dsimp only
    exact recCliqueDim_eq_card_evenClique d _ _ (Or.inr (by omega))
  · have hpk : p < k := by omega
    dsimp only
    rw [recCliqueDim_eq_card_evenClique d _ _ (Or.inr (by omega)),
      recCliqueDim_eq_card_evenClique (d - 1) _ _ (Or.inr (by omega))]

end RecursiveAlgorithm

end Papers.arxiv_2106_01275
