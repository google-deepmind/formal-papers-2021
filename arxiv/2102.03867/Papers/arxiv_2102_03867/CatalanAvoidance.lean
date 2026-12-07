module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867v4, https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

import Mathlib.Order.Interval.Finset.Fin

/-!
# Catalan Enumeration of Length-Three Pattern Avoidance

Self-contained proof of Knuth's maximum-element decomposition, dihedral pattern-avoidance
equivalences, and the Simion–Schmidt bijection between `132`-avoiding and `123`-avoiding
permutations, yielding `|S_n(τ)| = C_n` for every length-3 pattern `τ` (used for the constant term
of `P_{n, τ}(x)` in Subsection 3.2 of `arXiv:2102.03867v4`, `pmp.tex` line 574).

## Main declarations

- `maxPos`, `leftSubperm`, `rightSubperm`, `knuthJoin132`, `avoidsPattern_perm132_succ_iff`,
  `knuthAvoids132Equiv`, `card_avoidsPattern_perm132_eq_catalan`: Knuth's `132`-avoidance
  decomposition and Catalan enumeration.
- `avoidsReverseEquiv`, `avoidsComplementEquiv`, `avoidsRevComplementEquiv`, `avoidsInvEquiv`,
  `card_avoidsPattern_perm231_eq_catalan`, `card_avoidsPattern_perm312_eq_catalan`,
  `card_avoidsPattern_perm213_eq_catalan`: dihedral avoidance equivalences and Catalan counts.
- `lrMinValFinset`, `prefixMin`, `simionSchmidtTo123`, `simionSchmidtTo132`, `avoids132Equiv123`,
  `isStatWilfEquivalent_lrMin_perm132_perm123`, `card_avoidsPattern_perm123_eq_catalan`,
  `card_avoidsPattern_perm321_eq_catalan`: Simion–Schmidt bijection and Catalan counts.
- `card_avoidsPattern_eq_catalan_of_size_eq_three`, `isWilfEquivalent_of_size_eq_three`:
  unified length-3 Catalan theorem and Wilf-equivalence.

## Source correspondence

- Subsection 3.2 constant term (`pmp.tex` line 574, citing classical length-3 Catalan avoidance):
  `card_avoidsPattern_eq_catalan_of_size_eq_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)
open Equiv.Perm


/-! ### Knuth's `132`-avoidance decomposition and Catalan enumeration -/


section Knuth132

variable {n : ℕ}

/-- Position `ω.symm (Fin.last n)` of the maximum value `n` in `ω : Perm (Fin (n + 1))`. -/
def maxPos (ω : Perm (Fin (n + 1))) : Fin (n + 1) := ω.symm (Fin.last n)
theorem maxPos_def (ω : Perm (Fin (n + 1))) : (maxPos ω) = ω.symm (Fin.last n) := by rfl
@[simp, grind =] theorem apply_maxPos (ω : Perm (Fin (n + 1))) : ω (maxPos ω) = Fin.last n :=
  ω.apply_symm_apply (Fin.last n)

/-- Every index distinct from `(maxPos ω)` takes a value strictly less than `n`. -/
theorem val_apply_lt_of_ne_maxPos {ω : Perm (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ≠ (maxPos ω)) :
    (ω i).val < n := by
  have hne : ω i ≠ Fin.last n := fun h ↦ hi (ω.symm_apply_eq.mpr h.symm).symm
  have hval : (ω i).val ≠ n := fun h ↦ hne (Fin.ext h)
  have := (ω i).isLt; omega

/-- Standardized subpermutation of `ω : Perm (Fin (n + 1))` on the `(maxPos ω).val` indices strictly
to the left of `(maxPos ω)`. -/
def leftSubperm (ω : Perm (Fin (n + 1))) : Perm (Fin (maxPos ω).val) :=
  standardize (fun i : Fin (maxPos ω).val ↦ ω ⟨i.val, i.isLt.trans (maxPos ω).isLt⟩)
    (fun _ _ h ↦ Fin.ext (Fin.mk.inj (ω.injective h)))
theorem leftSubperm_def (ω : Perm (Fin (n + 1))) :
    leftSubperm ω =
      standardize (fun i : Fin (maxPos ω).val ↦ ω ⟨i.val, i.isLt.trans (maxPos ω).isLt⟩)
      (fun _ _ h ↦ Fin.ext (Fin.mk.inj (ω.injective h))) := by rfl

/-- `(leftSubperm ω)` is order-isomorphic to the restriction of `ω` left of `(maxPos ω)`. -/
theorem isOrderIsomorphic_leftSubperm (ω : Perm (Fin (n + 1))) :
    IsOrderIsomorphic (leftSubperm ω)
      (fun i : Fin (maxPos ω).val ↦ ω ⟨i.val, i.isLt.trans (maxPos ω).isLt⟩) :=
  isOrderIsomorphic_standardize _ _
@[simp, grind =] theorem leftSubperm_lt_iff (ω : Perm (Fin (n + 1))) (i j : Fin (maxPos ω).val) :
    (leftSubperm ω) i < (leftSubperm ω) j ↔
      ω ⟨i.val, i.isLt.trans (maxPos ω).isLt⟩ < ω ⟨j.val, j.isLt.trans (maxPos ω).isLt⟩ :=
  standardize_lt_iff _ _ i j

/-- Standardized subpermutation of `ω : Perm (Fin (n + 1))` on the `n - (maxPos ω).val` indices
strictly to the right of `(maxPos ω)`. -/
def rightSubperm (ω : Perm (Fin (n + 1))) : Perm (Fin (n - (maxPos ω).val)) :=
  standardize
    (fun i : Fin (n - (maxPos ω).val) ↦
      ω ⟨(maxPos ω).val + 1 + i.val, by have := i.isLt; have := (maxPos ω).isLt; omega⟩)
    (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (ω.injective h); omega))
theorem rightSubperm_def (ω : Perm (Fin (n + 1))) :
    (rightSubperm ω) = standardize
      (fun i : Fin (n - (maxPos ω).val) ↦
        ω ⟨(maxPos ω).val + 1 + i.val, by have := i.isLt; have := (maxPos ω).isLt; omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (ω.injective h); omega)) := by rfl

/-- `(rightSubperm ω)` is order-isomorphic to the restriction of `ω` right of `(maxPos ω)`. -/
theorem isOrderIsomorphic_rightSubperm (ω : Perm (Fin (n + 1))) :
    IsOrderIsomorphic (rightSubperm ω) (fun i : Fin (n - (maxPos ω).val) ↦
      ω ⟨(maxPos ω).val + 1 + i.val, by have := i.isLt; have := (maxPos ω).isLt; omega⟩) :=
  isOrderIsomorphic_standardize _ _
@[simp, grind =] theorem rightSubperm_lt_iff (ω : Perm (Fin (n + 1)))
    (i j : Fin (n - (maxPos ω).val)) :
    (rightSubperm ω) i < (rightSubperm ω) j ↔
      ω ⟨(maxPos ω).val + 1 + i.val, by have := i.isLt; have := (maxPos ω).isLt; omega⟩ <
        ω ⟨(maxPos ω).val + 1 + j.val, by have := j.isLt; have := (maxPos ω).isLt; omega⟩ :=
  standardize_lt_iff _ _ i j

/-- Assemble a permutation in `Perm (Fin (n + 1))` placing `ωL` shifted up by `n - k.val` before
position `k`, the maximum value `n` at position `k`, and `ωR` after position `k`. -/
def knuthJoin132 (k : Fin (n + 1)) (ωL : Perm (Fin k.val)) (ωR : Perm (Fin (n - k.val))) :
    Perm (Fin (n + 1)) where
  toFun x :=
    if hx1 : x.val < k.val then
      ⟨n - k.val + (ωL ⟨x.val, hx1⟩).val,
        by have := (ωL ⟨x.val, hx1⟩).isLt; have := k.isLt; omega⟩
    else if hx2 : x.val = k.val then Fin.last n
    else ⟨(ωR ⟨x.val - (k.val + 1), by have := x.isLt; omega⟩).val,
      by have := (ωR ⟨x.val - (k.val + 1), by have := x.isLt; omega⟩).isLt; omega⟩
  invFun y :=
    if hy1 : y.val < n - k.val then
      ⟨k.val + 1 + (ωR.symm ⟨y.val, hy1⟩).val,
        by have := (ωR.symm ⟨y.val, hy1⟩).isLt; have := k.isLt; omega⟩
    else if hy2 : y.val < n then
      ⟨(ωL.symm ⟨y.val - (n - k.val), by have := k.isLt; omega⟩).val,
        by have := (ωL.symm ⟨y.val - (n - k.val), by have := k.isLt; omega⟩).isLt
           have := k.isLt; omega⟩
    else k
  left_inv x := by
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · have hx1 : x.val < k.val := hlt
      have hv1 : ¬ (n - k.val + (ωL ⟨x.val, hx1⟩).val < n - k.val) := by omega
      have hv2 : n - k.val + (ωL ⟨x.val, hx1⟩).val < n := by
        have := (ωL ⟨x.val, hx1⟩).isLt; have := k.isLt; omega
      simp only [hx1, ↓reduceDIte, hv1, hv2]; refine Fin.ext ?_; dsimp only
      exact congrArg Fin.val ((congrArg ωL.symm (Fin.ext (by dsimp; omega))).trans
        (ωL.symm_apply_apply ⟨x.val, hx1⟩))
    · have hk1 : ¬ (x.val < x.val) := Nat.lt_irrefl _
      have hn1 : ¬ ((Fin.last n).val < n - x.val) := by simp
      have hn2 : ¬ ((Fin.last n).val < n) := by simp
      simp only [hk1, ↓reduceDIte, hn1, hn2]
    · have hx1 : ¬ (x.val < k.val) := by have h1 : k.val < x.val := hgt; omega
      have hx2 : ¬ (x.val = k.val) := by have h1 : k.val < x.val := hgt; omega
      have hv1 : (ωR ⟨x.val - (k.val + 1), by have := x.isLt; omega⟩).val < n - k.val := (ωR _).isLt
      simp only [hx1, hx2, ↓reduceDIte, hv1]; refine Fin.ext ?_; dsimp only
      have harg : (ωR.symm ⟨(ωR ⟨x.val - (k.val + 1), by have := x.isLt; omega⟩).val, hv1⟩).val =
          x.val - (k.val + 1) := congrArg Fin.val ((congrArg ωR.symm (Fin.ext rfl)).trans
            (ωR.symm_apply_apply ⟨x.val - (k.val + 1), by have := x.isLt; omega⟩))
      have h1 : k.val < x.val := hgt; omega
  right_inv y := by
    by_cases hy1 : y.val < n - k.val
    · have hp1 : ¬ (k.val + 1 + (ωR.symm ⟨y.val, hy1⟩).val < k.val) := by omega
      have hp2 : ¬ (k.val + 1 + (ωR.symm ⟨y.val, hy1⟩).val = k.val) := by omega
      simp only [hy1, ↓reduceDIte, hp1, hp2]; refine Fin.ext ?_; dsimp only
      exact congrArg Fin.val ((congrArg ωR (Fin.ext (by dsimp; omega))).trans
        (ωR.apply_symm_apply ⟨y.val, hy1⟩))
    · by_cases hy2 : y.val < n
      · have hp1 : (ωL.symm ⟨y.val - (n - k.val), by have := k.isLt; omega⟩).val < k.val :=
          (ωL.symm _).isLt
        simp only [hy1, hy2, ↓reduceDIte, hp1]; refine Fin.ext ?_; dsimp only
        have harg : (ωL ⟨(ωL.symm ⟨y.val - (n - k.val), by have := k.isLt; omega⟩).val, hp1⟩).val =
            y.val - (n - k.val) := congrArg Fin.val ((congrArg ωL (Fin.ext rfl)).trans
              (ωL.apply_symm_apply ⟨y.val - (n - k.val), by have := k.isLt; omega⟩))
        omega
      · have hk1 : ¬ (k.val < k.val) := Nat.lt_irrefl _
        simp only [hy1, hy2, ↓reduceDIte, hk1]; ext; have := y.isLt; simp only [Fin.val_last]; omega

/-- Evaluation of `knuthJoin132` strictly to the left of `k`. -/
theorem val_knuthJoin132_of_lt (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) {x : Fin (n + 1)} (hx : x < k) :
    (knuthJoin132 k ωL ωR x).val = n - k.val + (ωL ⟨x.val, hx⟩).val := by
  have hx' : x.val < k.val := hx; simp only [knuthJoin132, Equiv.coe_fn_mk, hx', ↓reduceDIte]

@[simp, grind =] theorem knuthJoin132_self (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) : knuthJoin132 k ωL ωR k = Fin.last n := by
  have hk : ¬ (k.val < k.val) := Nat.lt_irrefl _
  simp only [knuthJoin132, Equiv.coe_fn_mk, hk, ↓reduceDIte]

/-- Evaluation of `knuthJoin132` strictly to the right of `k`. -/
theorem val_knuthJoin132_of_gt (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) {x : Fin (n + 1)} (hx : k < x) :
    (knuthJoin132 k ωL ωR x).val =
      (ωR ⟨x.val - (k.val + 1), by have := x.isLt; omega⟩).val := by
  have hx1 : ¬ (x.val < k.val) := by have hlt : k.val < x.val := hx; omega
  have hx2 : ¬ (x.val = k.val) := by have hlt : k.val < x.val := hx; omega
  simp only [knuthJoin132, Equiv.coe_fn_mk, hx1, hx2, ↓reduceDIte]

@[simp, grind =] theorem maxPos_knuthJoin132 (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) : (maxPos (knuthJoin132 k ωL ωR)) = k :=
  (knuthJoin132 k ωL ωR).symm_apply_eq.mpr (knuthJoin132_self k ωL ωR).symm

/-- `leftSubperm` of `knuthJoin132 k ωL ωR` recovers `ωL` point-by-point. -/
theorem val_leftSubperm_knuthJoin132 (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) (i : Fin (maxPos (knuthJoin132 k ωL ωR)).val) :
    ((leftSubperm (knuthJoin132 k ωL ωR)) i).val =
      (ωL (i.cast (congrArg Fin.val (maxPos_knuthJoin132 k ωL ωR)))).val := by
  have hmax : (maxPos (knuthJoin132 k ωL ωR)).val = k.val :=
    congrArg Fin.val (maxPos_knuthJoin132 k ωL ωR)
  let ωL' := (finCongr hmax).trans (ωL.trans (finCongr hmax.symm))
  have hiso : IsOrderIsomorphic (leftSubperm (knuthJoin132 k ωL ωR)) ωL' := fun a b ↦ by
    rw [leftSubperm_lt_iff]
    have ha : (⟨a.val, a.isLt.trans (maxPos (knuthJoin132 k ωL ωR)).isLt⟩ : Fin (n + 1)) < k :=
      Fin.mk_lt_mk.mpr (by have := a.isLt; omega)
    have hb : (⟨b.val, b.isLt.trans (maxPos (knuthJoin132 k ωL ωR)).isLt⟩ : Fin (n + 1)) < k :=
      Fin.mk_lt_mk.mpr (by have := b.isLt; omega)
    rw [Fin.lt_def, val_knuthJoin132_of_lt k ωL ωR ha, val_knuthJoin132_of_lt k ωL ωR hb,
      Nat.add_lt_add_iff_left]; exact Iff.rfl
  exact congrArg Fin.val
    (DFunLike.congr_fun (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm hiso) i)

/-- `rightSubperm` of `knuthJoin132 k ωL ωR` recovers `ωR` point-by-point. -/
theorem val_rightSubperm_knuthJoin132 (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) (i : Fin (n - (maxPos (knuthJoin132 k ωL ωR)).val)) :
    ((rightSubperm (knuthJoin132 k ωL ωR)) i).val =
      (ωR (i.cast (by rw [maxPos_knuthJoin132]))).val := by
  have hmax := congrArg Fin.val (maxPos_knuthJoin132 k ωL ωR)
  have hk : n - (maxPos (knuthJoin132 k ωL ωR)).val = n - k.val := by omega
  let ωR' := (finCongr hk).trans (ωR.trans (finCongr hk.symm))
  have hiso : IsOrderIsomorphic (rightSubperm (knuthJoin132 k ωL ωR)) ωR' := fun a b ↦ by
    rw [rightSubperm_lt_iff]
    have ha : k < (⟨(maxPos (knuthJoin132 k ωL ωR)).val + 1 + a.val,
        by have := a.isLt; have := (maxPos (knuthJoin132 k ωL ωR)).isLt; omega⟩ : Fin (n + 1)) :=
      Fin.mk_lt_mk.mpr (by omega)
    have hb : k < (⟨(maxPos (knuthJoin132 k ωL ωR)).val + 1 + b.val,
        by have := b.isLt; have := (maxPos (knuthJoin132 k ωL ωR)).isLt; omega⟩ : Fin (n + 1)) :=
      Fin.mk_lt_mk.mpr (by omega)
    rw [Fin.lt_def, val_knuthJoin132_of_gt k ωL ωR ha, val_knuthJoin132_of_gt k ωL ωR hb]
    have ha_idx : (⟨(maxPos (knuthJoin132 k ωL ωR)).val + 1 + a.val - (k.val + 1),
        by have := a.isLt; omega⟩ : Fin (n - k.val)) = a.cast hk := Fin.ext (by dsimp; omega)
    have hb_idx : (⟨(maxPos (knuthJoin132 k ωL ωR)).val + 1 + b.val - (k.val + 1),
        by have := b.isLt; omega⟩ : Fin (n - k.val)) = b.cast hk := Fin.ext (by dsimp; omega)
    rw [ha_idx, hb_idx]; exact Iff.rfl
  exact congrArg Fin.val
    (DFunLike.congr_fun (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm hiso) i)

/-- Reassembling `(leftSubperm ω)` and `(rightSubperm ω)` via `knuthJoin132` recovers `ω` whenever
values left of `(maxPos ω)` lie in `[n - (maxPos ω).val, n)` and values right of `(maxPos ω)` lie in
`[0, n - (maxPos ω).val)`. -/
theorem knuthJoin132_leftSubperm_rightSubperm (ω : Perm (Fin (n + 1)))
    (hL_sep : ∀ i : Fin (n + 1), i < (maxPos ω) → n - (maxPos ω).val ≤ (ω i).val)
    (hR_sep : ∀ j : Fin (n + 1), (maxPos ω) < j → (ω j).val < n - (maxPos ω).val) :
    knuthJoin132 (maxPos ω) (leftSubperm ω) (rightSubperm ω) = ω := by
  let k := (maxPos ω)
  have hL_lt : ∀ i : Fin k.val, (ω ⟨i.val, i.isLt.trans k.isLt⟩).val - (n - k.val) < k.val :=
    fun i ↦ by
      have hlt := val_apply_lt_of_ne_maxPos
        (Fin.ne_of_lt (show (⟨i.val, i.isLt.trans k.isLt⟩ : Fin (n + 1)) < k from i.isLt))
      have hge := hL_sep ⟨i.val, i.isLt.trans k.isLt⟩ i.isLt; omega
  let pL_fun : Fin k.val → Fin k.val := fun i ↦
    ⟨(ω ⟨i.val, i.isLt.trans k.isLt⟩).val - (n - k.val), hL_lt i⟩
  have hpL_inj : Function.Injective pL_fun := fun a b hab ↦ by
    have hval := congrArg Fin.val hab; dsimp [pL_fun] at hval
    have ha := hL_sep ⟨a.val, a.isLt.trans k.isLt⟩ a.isLt
    have hb := hL_sep ⟨b.val, b.isLt.trans k.isLt⟩ b.isLt
    exact Fin.ext (Fin.mk.inj (ω.injective (Fin.ext (by omega))))
  let pL : Perm (Fin k.val) := Equiv.ofBijective pL_fun (Finite.injective_iff_bijective.mp hpL_inj)
  have hpL_eq : (leftSubperm ω) = pL := IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun a b ↦ by
    rw [leftSubperm_lt_iff, Fin.lt_def, Fin.lt_def]
    have hsub_lt (u v d : ℕ) (hu : d ≤ u) (hv : d ≤ v) : u < v ↔ u - d < v - d := by omega
    exact hsub_lt _ _ _ (hL_sep ⟨a.val, a.isLt.trans k.isLt⟩ a.isLt)
      (hL_sep ⟨b.val, b.isLt.trans k.isLt⟩ b.isLt)
  have hR_lt : ∀ i : Fin (n - k.val),
      (ω ⟨k.val + 1 + i.val, by have := i.isLt; have := k.isLt; omega⟩).val < n - k.val :=
    fun i ↦ hR_sep ⟨k.val + 1 + i.val, by have := i.isLt; have := k.isLt; omega⟩
      (Fin.mk_lt_mk.mpr (by change k.val < k.val + 1 + i.val; omega))
  let pR_fun : Fin (n - k.val) → Fin (n - k.val) := fun i ↦
    ⟨(ω ⟨k.val + 1 + i.val, by have := i.isLt; have := k.isLt; omega⟩).val, hR_lt i⟩
  have hpR_inj : Function.Injective pR_fun := fun a b hab ↦ by
    have hval := congrArg Fin.val hab; dsimp [pR_fun] at hval
    have hmk := Fin.mk.inj (ω.injective (Fin.ext hval)); exact Fin.ext (by omega)
  let pR := Equiv.ofBijective pR_fun (Finite.injective_iff_bijective.mp hpR_inj)
  have hpR_eq : (rightSubperm ω) = pR := IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun a b ↦ by
    rw [rightSubperm_lt_iff, Fin.lt_def, Fin.lt_def]; exact Iff.rfl
  ext x; rcases lt_trichotomy x k with hxk | rfl | hkx
  · rw [val_knuthJoin132_of_lt k (leftSubperm ω) (rightSubperm ω) hxk, hpL_eq]
    change n - k.val + ((ω ⟨x.val, _⟩).val - (n - k.val)) = (ω x).val
    have hge := hL_sep x hxk; simp only [Fin.eta]; omega
  · rw [knuthJoin132_self, apply_maxPos]
  · rw [val_knuthJoin132_of_gt k (leftSubperm ω) (rightSubperm ω) hkx, hpR_eq]
    change (ω ⟨k.val + 1 + (x.val - (k.val + 1)), _⟩).val = (ω x).val
    have hidx : (⟨k.val + 1 + (x.val - (k.val + 1)),
        by have := x.isLt; omega⟩ : Fin (n + 1)) = x :=
      Fin.ext (by dsimp; have hlt : k.val < x.val := hkx; omega)
    rw [hidx]

/-- **Knuth's `132`-avoidance decomposition**: `ω : Perm (Fin (n + 1))` avoids `132` if and only if
every index left of `k = (maxPos ω)` takes a value in `[n - k.val, n)`, every index right of `k`
takes a value in `[0, n - k.val)`, and both `(leftSubperm ω)` and `(rightSubperm ω)` avoid `132`. -/
theorem avoidsPattern_perm132_succ_iff (ω : Perm (Fin (n + 1))) :
    ω.AvoidsPattern PatternPerm.perm132 ↔
      (∀ i : Fin (n + 1), i < (maxPos ω) → n - (maxPos ω).val ≤ (ω i).val ∧ (ω i).val < n) ∧
        (∀ j : Fin (n + 1), (maxPos ω) < j → (ω j).val < n - (maxPos ω).val) ∧
        (leftSubperm ω).AvoidsPattern PatternPerm.perm132 ∧
        (rightSubperm ω).AvoidsPattern PatternPerm.perm132 := by
  let k := (maxPos ω)
  constructor
  · intro hω
    have hω_iff := (avoidsPattern_perm132_iff ω).mp hω
    have hcross : ∀ i j : Fin (n + 1), i < k → k < j → ω j < ω i := fun i j hik hkj ↦ by
      rcases lt_trichotomy (ω j) (ω i) with hlt | heq | hgt
      · exact hlt
      · exact absurd (ω.injective heq) (hik.trans hkj).ne'
      · have hj_lt : ω j < ω k := by
          rw [apply_maxPos]; exact Fin.mk_lt_mk.mpr (val_apply_lt_of_ne_maxPos hkj.ne')
        exact False.elim (hω_iff i k j hik hkj ⟨hgt, hj_lt⟩)
    have hL_sep : ∀ i : Fin (n + 1), i < k → n - k.val ≤ (ω i).val ∧ (ω i).val < n :=
      fun i hik ↦ ⟨by
        have hsub : (Finset.Ioi k).image ω ⊆ Finset.Iio (ω i) := fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          exact Finset.mem_Iio.mpr (hcross i j hik (Finset.mem_Ioi.mp hj))
        have hcard := (Finset.card_image_of_injective _ ω.injective).symm.trans_le
          (Finset.card_le_card hsub)
        rw [Fin.card_Ioi, Fin.card_Iio] at hcard; omega, val_apply_lt_of_ne_maxPos hik.ne⟩
    have hR_sep : ∀ j : Fin (n + 1), k < j → (ω j).val < n - k.val := fun j hkj ↦ by
      have hsub : (Finset.Iic k).image ω ⊆ Finset.Ioi (ω j) := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        rcases eq_or_lt_of_le (Finset.mem_Iic.mp hi) with rfl | hik
        · rw [apply_maxPos]
          exact Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (val_apply_lt_of_ne_maxPos hkj.ne'))
        · exact Finset.mem_Ioi.mpr (hcross i j hik hkj)
      have hcard := (Finset.card_image_of_injective _ ω.injective).symm.trans_le
        (Finset.card_le_card hsub)
      rw [Fin.card_Iic, Fin.card_Ioi] at hcard; have := (ω j).isLt; omega
    refine ⟨hL_sep, hR_sep,
      (avoidsPattern_perm132_iff _).mpr fun a b c hab hbc ⟨hac, hcb⟩ ↦
        hω_iff ⟨a.val, a.isLt.trans k.isLt⟩ ⟨b.val, b.isLt.trans k.isLt⟩
          ⟨c.val, c.isLt.trans k.isLt⟩ hab hbc
          ⟨(leftSubperm_lt_iff ω a c).mp hac, (leftSubperm_lt_iff ω c b).mp hcb⟩,
      (avoidsPattern_perm132_iff _).mpr fun a b c hab hbc ⟨hac, hcb⟩ ↦
        hω_iff ⟨k.val + 1 + a.val, by have := a.isLt; have := k.isLt; omega⟩
          ⟨k.val + 1 + b.val, by have := b.isLt; have := k.isLt; omega⟩
          ⟨k.val + 1 + c.val, by have := c.isLt; have := k.isLt; omega⟩
          (Fin.mk_lt_mk.mpr (by have hlt : a.val < b.val := hab; omega))
          (Fin.mk_lt_mk.mpr (by have hlt : b.val < c.val := hbc; omega))
          ⟨(rightSubperm_lt_iff ω a c).mp hac, (rightSubperm_lt_iff ω c b).mp hcb⟩⟩
  · rintro ⟨hL_sep, hR_sep, hL_av, hR_av⟩
    refine (avoidsPattern_perm132_iff ω).mpr fun a b c hab hbc ⟨hac, hcb⟩ ↦ ?_
    rcases lt_trichotomy c k with hck | rfl | hkc
    · have hbk : b < k := hbc.trans hck; have hak : a < k := hab.trans hbk
      exact (avoidsPattern_perm132_iff (leftSubperm ω)).mp hL_av
        ⟨a.val, hak⟩ ⟨b.val, hbk⟩ ⟨c.val, hck⟩ hab hbc
        ⟨(leftSubperm_lt_iff ω ⟨a.val, hak⟩ ⟨c.val, hck⟩).mpr (by simpa),
          (leftSubperm_lt_iff ω ⟨c.val, hck⟩ ⟨b.val, hbk⟩).mpr (by simpa)⟩
    · rw [apply_maxPos] at hcb; exact absurd hcb (not_lt_of_ge (Fin.le_last _))
    · rcases lt_trichotomy a k with hak | rfl | hka
      · have ha_ge := (hL_sep a hak).1; have hc_lt := hR_sep c hkc
        have hac_val : (ω a).val < (ω c).val := hac; omega
      · rw [apply_maxPos] at hac; exact absurd hac (not_lt_of_ge (Fin.le_last _))
      · have hkb : k < b := hka.trans hab
        let a' : Fin (n - k.val) := ⟨a.val - (k.val + 1), by have := a.isLt; omega⟩
        let b' : Fin (n - k.val) := ⟨b.val - (k.val + 1), by have := b.isLt; omega⟩
        let c' : Fin (n - k.val) := ⟨c.val - (k.val + 1), by have := c.isLt; omega⟩
        have ha_eq : (⟨k.val + 1 + a'.val, by have := a'.isLt; have := k.isLt; omega⟩ :
            Fin (n + 1)) = a := Fin.ext (by dsimp [a']; have hlt : k.val < a.val := hka; omega)
        have hb_eq : (⟨k.val + 1 + b'.val, by have := b'.isLt; have := k.isLt; omega⟩ :
            Fin (n + 1)) = b := Fin.ext (by dsimp [b']; have hlt : k.val < b.val := hkb; omega)
        have hc_eq : (⟨k.val + 1 + c'.val, by have := c'.isLt; have := k.isLt; omega⟩ :
            Fin (n + 1)) = c := Fin.ext (by dsimp [c']; have hlt : k.val < c.val := hkc; omega)
        exact (avoidsPattern_perm132_iff (rightSubperm ω)).mp hR_av a' b' c'
          (Fin.mk_lt_mk.mpr (by
            have h1 : k.val < a.val := hka; have h2 : a.val < b.val := hab; omega))
          (Fin.mk_lt_mk.mpr (by
            have h1 : k.val < b.val := hkb; have h2 : b.val < c.val := hbc; omega))
          ⟨(rightSubperm_lt_iff ω a' c').mpr (by rw [ha_eq, hc_eq]; exact hac),
            (rightSubperm_lt_iff ω c' b').mpr (by rw [hc_eq, hb_eq]; exact hcb)⟩

private lemma avoidsPattern_congr_val {a b : ℕ} (hab : a = b) {p : Perm (Fin a)} {q : Perm (Fin b)}
    (hval : ∀ i : Fin a, (p i).val = (q (i.cast hab)).val) (τ : PatternPerm) :
    p.AvoidsPattern τ ↔ q.AvoidsPattern τ := by
  subst hab; rw [show p = q from Equiv.ext fun i ↦ Fin.ext (hval i)]

/-- `knuthJoin132 k ωL ωR` avoids `132` iff both `ωL` and `ωR` avoid `132`. -/
theorem avoidsPattern_perm132_knuthJoin132_iff (k : Fin (n + 1)) (ωL : Perm (Fin k.val))
    (ωR : Perm (Fin (n - k.val))) :
    (knuthJoin132 k ωL ωR).AvoidsPattern PatternPerm.perm132 ↔
      ωL.AvoidsPattern PatternPerm.perm132 ∧ ωR.AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_succ_iff,
    avoidsPattern_congr_val (congrArg Fin.val (maxPos_knuthJoin132 k ωL ωR))
      (val_leftSubperm_knuthJoin132 k ωL ωR) PatternPerm.perm132,
    avoidsPattern_congr_val (by rw [maxPos_knuthJoin132])
      (val_rightSubperm_knuthJoin132 k ωL ωR) PatternPerm.perm132]
  refine ⟨fun h ↦ h.2.2, fun ⟨hL, hR⟩ ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, hL, hR⟩⟩
  · rw [maxPos_knuthJoin132] at hi ⊢; rw [val_knuthJoin132_of_lt k ωL ωR hi]
    have := (ωL ⟨i.val, hi⟩).isLt; have := k.isLt; omega
  · rw [maxPos_knuthJoin132] at hj ⊢; rw [val_knuthJoin132_of_gt k ωL ωR hj]; exact (ωR _).isLt

private lemma sigma_avoids132_ext
    {p q : Σ k : Fin (n + 1),
      {ωL : Perm (Fin k.val) // ωL.AvoidsPattern PatternPerm.perm132} ×
        {ωR : Perm (Fin (n - k.val)) // ωR.AvoidsPattern PatternPerm.perm132}}
    (hk : p.1 = q.1)
    (hL : ∀ i : Fin p.1.val, (p.2.1.1 i).val = (q.2.1.1 (i.cast (congrArg Fin.val hk))).val)
    (hR : ∀ j : Fin (n - p.1.val), (p.2.2.1 j).val = (q.2.2.1 (j.cast (by rw [hk]))).val) :
    p = q := by
  rcases p with ⟨k₁, ⟨ωL₁, _⟩, ⟨ωR₁, _⟩⟩; rcases q with ⟨k₂, ⟨ωL₂, _⟩, ⟨ωR₂, _⟩⟩
  dsimp only at hk hL hR; subst hk; congr 1; ext1
  · exact Subtype.ext (Equiv.ext fun i ↦ Fin.ext (hL i))
  · exact Subtype.ext (Equiv.ext fun j ↦ Fin.ext (hR j))

/-- Explicit Knuth bijection decomposing `132`-avoiding permutations of `Fin (n + 1)` by the
position `k` of the maximum value `n` into pairs of `132`-avoiding permutations of sizes `k` and
`n - k`. -/
def knuthAvoids132Equiv (n : ℕ) :
    {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm132} ≃
      Σ k : Fin (n + 1),
        {ωL : Perm (Fin k.val) // ωL.AvoidsPattern PatternPerm.perm132} ×
          {ωR : Perm (Fin (n - k.val)) // ωR.AvoidsPattern PatternPerm.perm132} where
  toFun x := ⟨maxPos x.1, ⟨leftSubperm x.1, ((avoidsPattern_perm132_succ_iff x.1).mp x.2).2.2.1⟩,
    ⟨(rightSubperm x.1), ((avoidsPattern_perm132_succ_iff x.1).mp x.2).2.2.2⟩⟩
  invFun p := ⟨knuthJoin132 p.1 p.2.1.1 p.2.2.1,
    (avoidsPattern_perm132_knuthJoin132_iff p.1 p.2.1.1 p.2.2.1).mpr ⟨p.2.1.2, p.2.2.2⟩⟩
  left_inv x := Subtype.ext <| by
    have h := (avoidsPattern_perm132_succ_iff x.1).mp x.2
    exact knuthJoin132_leftSubperm_rightSubperm x.1 (fun i hi ↦ (h.1 i hi).1) h.2.1
  right_inv p := sigma_avoids132_ext (maxPos_knuthJoin132 p.1 p.2.1.1 p.2.2.1)
    (val_leftSubperm_knuthJoin132 p.1 p.2.1.1 p.2.2.1)
    (val_rightSubperm_knuthJoin132 p.1 p.2.1.1 p.2.2.1)
@[simp, grind =] theorem knuthAvoids132Equiv_apply (n : ℕ)
    (x : {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm132}) :
    knuthAvoids132Equiv n x =
      ⟨(maxPos x.1), ⟨(leftSubperm x.1), ((avoidsPattern_perm132_succ_iff x.1).mp x.2).2.2.1⟩,
        ⟨(rightSubperm x.1), ((avoidsPattern_perm132_succ_iff x.1).mp x.2).2.2.2⟩⟩ := by rfl
@[simp, grind =] theorem knuthAvoids132Equiv_symm_apply (n : ℕ)
    (p : Σ k : Fin (n + 1),
      {ωL : Perm (Fin k.val) // ωL.AvoidsPattern PatternPerm.perm132} ×
        {ωR : Perm (Fin (n - k.val)) // ωR.AvoidsPattern PatternPerm.perm132}) :
    ((knuthAvoids132Equiv n).symm p).1 = knuthJoin132 p.1 p.2.1.1 p.2.2.1 := by rfl

/-- **Knuth's `132`-avoidance Catalan theorem**: the number of `132`-avoiding permutations of
`Fin n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_avoidsPattern_perm132_eq_catalan (n : ℕ) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132)).card =
      catalan n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | n
    · rw [catalan_zero, ← Fintype.card_subtype]
      have : Unique {ω : Perm (Fin 0) // ω.AvoidsPattern PatternPerm.perm132} :=
        { default := ⟨1, avoidsPattern_zero 1 _⟩
          uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
      exact Fintype.card_unique
    · rw [← Fintype.card_subtype, Fintype.card_congr (knuthAvoids132Equiv n),
        Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype,
        ih k.val k.isLt, ih (n - k.val) (Nat.lt_succ_of_le (Nat.sub_le n k.val))]

end Knuth132

/-! ### Dihedral symmetries for `231`, `312`, and `213` -/

section DihedralCatalan

/-- Reversing positions (`ω ↦ ω * Fin.revPerm`) bijects `π`-avoiding permutations onto
`π.reverse`-avoiding permutations. -/
def avoidsReverseEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃ {ω : Perm (Fin n) // ω.AvoidsPattern π.reverse} where
  toFun x := ⟨x.1 * Fin.revPerm,
    by rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_reverse]; exact x.2⟩
  invFun y := ⟨y.1 * Fin.revPerm, (avoidsPattern_mul_revPerm_iff y.1 π).mpr y.2⟩
  left_inv _ := Subtype.ext (by ext i; simp)
  right_inv _ := Subtype.ext (by ext i; simp)
@[simp, grind =] theorem avoidsReverseEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsReverseEquiv n π x).1 = x.1 * Fin.revPerm := by rfl
@[simp, grind =] theorem avoidsReverseEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.reverse}) :
    ((avoidsReverseEquiv n π).symm y).1 = y.1 * Fin.revPerm := by rfl

/-- Complementing values (`ω ↦ Fin.revPerm * ω`) bijects `π`-avoiding permutations onto
`π.complement`-avoiding permutations. -/
def avoidsComplementEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern π.complement} where
  toFun x := ⟨Fin.revPerm * x.1,
    by rw [avoidsPattern_revPerm_mul_iff, PatternPerm.complement_complement]; exact x.2⟩
  invFun y := ⟨Fin.revPerm * y.1, (avoidsPattern_revPerm_mul_iff y.1 π).mpr y.2⟩
  left_inv _ := Subtype.ext (by ext i; simp)
  right_inv _ := Subtype.ext (by ext i; simp)
@[simp, grind =] theorem avoidsComplementEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsComplementEquiv n π x).1 = Fin.revPerm * x.1 := by rfl
@[simp, grind =] theorem avoidsComplementEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.complement}) :
    ((avoidsComplementEquiv n π).symm y).1 = Fin.revPerm * y.1 := by rfl

/-- Reverse-complementing (`ω ↦ Fin.revPerm * ω * Fin.revPerm`) bijects `π`-avoiding permutations
onto `π.revComplement`-avoiding permutations. -/
def avoidsRevComplementEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern π.revComplement} where
  toFun x := ⟨Fin.revPerm * x.1 * Fin.revPerm,
    by rw [avoidsPattern_revComplement_iff, PatternPerm.revComplement_revComplement]; exact x.2⟩
  invFun y := ⟨Fin.revPerm * y.1 * Fin.revPerm, (avoidsPattern_revComplement_iff y.1 π).mpr y.2⟩
  left_inv _ := Subtype.ext (by ext i; simp)
  right_inv _ := Subtype.ext (by ext i; simp)
@[simp, grind =] theorem avoidsRevComplementEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsRevComplementEquiv n π x).1 = Fin.revPerm * x.1 * Fin.revPerm := by rfl
@[simp, grind =] theorem avoidsRevComplementEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.revComplement}) :
    ((avoidsRevComplementEquiv n π).symm y).1 = Fin.revPerm * y.1 * Fin.revPerm := by rfl

/-- Inversion (`ω ↦ ω⁻¹`) bijects `π`-avoiding permutations onto `π.inv`-avoiding permutations. -/
def avoidsInvEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃ {ω : Perm (Fin n) // ω.AvoidsPattern π.inv} where
  toFun x := ⟨x.1⁻¹, by rw [avoidsPattern_inv_iff, PatternPerm.inv_inv]; exact x.2⟩
  invFun y := ⟨y.1⁻¹, (avoidsPattern_inv_iff y.1 π).mpr y.2⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv y := Subtype.ext (inv_inv y.1)
@[simp, grind =] theorem avoidsInvEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) : (avoidsInvEquiv n π x).1 = x.1⁻¹ := by rfl
@[simp, grind =] theorem avoidsInvEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.inv}) :
    ((avoidsInvEquiv n π).symm y).1 = y.1⁻¹ := by rfl

/-- Avoidance count is invariant under pattern reversal. -/
theorem card_avoidsPattern_reverse (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.reverse)).card =
      (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (avoidsReverseEquiv n π)).symm

/-- Avoidance count is invariant under pattern complement. -/
theorem card_avoidsPattern_complement (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.complement)).card =
      (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (avoidsComplementEquiv n π)).symm

/-- Avoidance count is invariant under pattern reverse-complement. -/
theorem card_avoidsPattern_revComplement (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.revComplement)).card =
      (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (avoidsRevComplementEquiv n π)).symm

/-- Avoidance count is invariant under pattern inversion. -/
theorem card_avoidsPattern_inv (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.inv)).card =
      (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (avoidsInvEquiv n π)).symm

/-- The number of `231`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm231_eq_catalan (n : ℕ) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm231)).card =
      catalan n := by
  rw [← PatternPerm.reverse_perm132, card_avoidsPattern_reverse,
    card_avoidsPattern_perm132_eq_catalan]

/-- The number of `312`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm312_eq_catalan (n : ℕ) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm312)).card =
      catalan n := by
  rw [← PatternPerm.complement_perm132, card_avoidsPattern_complement,
    card_avoidsPattern_perm132_eq_catalan]

/-- The number of `213`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm213_eq_catalan (n : ℕ) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm213)).card =
      catalan n := by
  rw [← PatternPerm.revComplement_perm132, card_avoidsPattern_revComplement,
    card_avoidsPattern_perm132_eq_catalan]

end DihedralCatalan

/-! ### Left-to-right minima, prefix minima, and the Simion–Schmidt bijection -/

section SimionSchmidt

variable {n : ℕ}

/-- Equivalence between `Avoids123` and `AvoidsPattern PatternPerm.perm123`. -/
theorem avoids123_iff_avoidsPattern_perm123 (ω : Perm (Fin n)) :
    ω.Avoids123 ↔ ω.AvoidsPattern PatternPerm.perm123 := by
  rw [avoids123_def, avoidsPattern_iff, containsPattern_perm123_iff]

/-- The finset of left-to-right minimum values `(lrMinFinset ω).image ω` of `ω : Perm (Fin n)`. -/
def lrMinValFinset (ω : Perm (Fin n)) : Finset (Fin n) := (lrMinFinset ω).image ω
theorem lrMinValFinset_def (ω : Perm (Fin n)) : lrMinValFinset ω = (lrMinFinset ω).image ω := by rfl
@[simp, grind =] theorem mem_lrMinValFinset (ω : Perm (Fin n)) (v : Fin n) :
    v ∈ (lrMinValFinset ω) ↔ ∃ i : Fin n, ω.IsLRMin i ∧ ω i = v := by simp [lrMinValFinset_def]
@[grind =] theorem apply_mem_lrMinValFinset_iff (ω : Perm (Fin n)) (i : Fin n) :
    ω i ∈ (lrMinValFinset ω) ↔ ω.IsLRMin i :=
  ((mem_lrMinValFinset ω) (ω i)).trans
    ⟨fun ⟨_, hj, heq⟩ ↦ ω.injective heq ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
@[simp, grind =] theorem card_lrMinValFinset (ω : Perm (Fin n)) :
    (lrMinValFinset ω).card = (lrMinFinset ω).card := Finset.card_image_of_injective _ ω.injective

/-- The prefix minimum `min_{j ≤ i} ω j` of `ω : Perm (Fin n)` at position `i`. -/
def prefixMin (ω : Perm (Fin n)) (i : Fin n) : Fin n :=
  ((Finset.Iic i).image ω).min' ⟨ω i, Finset.mem_image_of_mem ω (Finset.mem_Iic.mpr le_rfl)⟩
theorem prefixMin_def (ω : Perm (Fin n)) (i : Fin n) :
    (prefixMin ω) i = ((Finset.Iic i).image ω).min'
      ⟨ω i, Finset.mem_image_of_mem ω (Finset.mem_Iic.mpr le_rfl)⟩ := by rfl

/-- `(prefixMin ω) i ≤ ω j` whenever `j ≤ i`. -/
theorem prefixMin_le_of_le (ω : Perm (Fin n)) {i j : Fin n} (hji : j ≤ i) :
    (prefixMin ω) i ≤ ω j := Finset.min'_le _ _ (Finset.mem_image_of_mem ω (Finset.mem_Iic.mpr hji))
/-- `(prefixMin ω) i ≤ ω i` for every `i`. -/
theorem prefixMin_le_self (ω : Perm (Fin n)) (i : Fin n) : (prefixMin ω) i ≤ ω i :=
  (prefixMin_le_of_le ω) le_rfl

/-- Every prefix minimum `(prefixMin ω) i` is attained at a left-to-right minimum `p ≤ i`. -/
theorem exists_lrMin_eq_prefixMin (ω : Perm (Fin n)) (i : Fin n) :
    ∃ p : Fin n, ω.IsLRMin p ∧ p ≤ i ∧ ω p = (prefixMin ω) i := by
  rcases Finset.mem_image.mp (Finset.min'_mem ((Finset.Iic i).image ω)
      ⟨ω i, Finset.mem_image_of_mem ω (Finset.mem_Iic.mpr le_rfl)⟩) with ⟨p, hp_le, hp_eq⟩
  have hpi : p ≤ i := Finset.mem_Iic.mp hp_le
  refine ⟨p, (isLRMin_def ω p).mpr fun q hqp ↦ lt_of_le_of_ne
    (hp_eq ▸ (prefixMin_le_of_le ω) (hqp.le.trans hpi)) fun h ↦ hqp.ne' (ω.injective h), hpi, hp_eq⟩

/-- Position `i` is a left-to-right minimum of `ω` iff `ω i = (prefixMin ω) i`. -/
theorem isLRMin_iff_apply_eq_prefixMin (ω : Perm (Fin n)) (i : Fin n) :
    ω.IsLRMin i ↔ ω i = (prefixMin ω) i := by
  refine ⟨fun hi ↦ le_antisymm (Finset.le_min' _ _ _ fun v hv ↦ ?_) ((prefixMin_le_self ω) i),
    fun heq ↦ (isLRMin_def ω i).mpr fun j hji ↦ lt_of_le_of_ne
      (heq ▸ (prefixMin_le_of_le ω) hji.le) fun h ↦ hji.ne' (ω.injective h)⟩
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  rcases eq_or_lt_of_le (Finset.mem_Iic.mp hj) with rfl | hji
  · exact le_rfl
  · exact ((isLRMin_def ω i).mp hi j hji).le

/-- Position `i` is not a left-to-right minimum of `ω` iff `(prefixMin ω) i < ω i`. -/
theorem prefixMin_lt_iff_not_isLRMin (ω : Perm (Fin n)) (i : Fin n) :
    (prefixMin ω) i < ω i ↔ ¬ ω.IsLRMin i := by
  rw [isLRMin_iff_apply_eq_prefixMin]
  exact ⟨fun h heq ↦ h.ne heq.symm, fun hne ↦ lt_of_le_of_ne (prefixMin_le_self ω i) (Ne.symm hne)⟩

/-- `(prefixMin ω)` is antitone (non-increasing). -/
theorem prefixMin_anti (ω : Perm (Fin n)) {i j : Fin n} (hij : i ≤ j) :
    (prefixMin ω) j ≤ (prefixMin ω) i := by
  obtain ⟨p, _, hpi, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω) i
  rw [← hp_eq]; exact (prefixMin_le_of_le ω) (hpi.trans hij)

/-- Two permutations with identical left-to-right minimum positions and values agree at every
left-to-right minimum position. -/
theorem eq_on_lrMinFinset_of_lrMinValFinset_eq {ω₁ ω₂ : Perm (Fin n)}
    (hP : lrMinFinset ω₁ = lrMinFinset ω₂) (hV : (lrMinValFinset ω₁) = (lrMinValFinset ω₂)) :
    ∀ p ∈ lrMinFinset ω₁, ω₁ p = ω₂ p := by
  let P := lrMinFinset ω₁; let V := (lrMinValFinset ω₁)
  let eP : Fin P.card ≃o P := P.orderIsoOfFin rfl
  let eV : Fin P.card ≃o V := V.orderIsoOfFin (card_lrMinValFinset ω₁)
  let φ₁ : Fin P.card → Fin P.card := fun r ↦
    eV.symm ⟨ω₁ (eP r.rev).1, Finset.mem_image_of_mem ω₁ (eP r.rev).2⟩
  let φ₂ : Fin P.card → Fin P.card := fun r ↦
    eV.symm ⟨ω₂ (eP r.rev).1, by
      dsimp only [V]; rw [hV, lrMinValFinset_def]
      exact Finset.mem_image_of_mem ω₂ (hP ▸ (eP r.rev).2)⟩
  have hsm₁ : StrictMono φ₁ := fun _ _ hab ↦
    eV.symm.strictMono <| strictAntiOn_lrMinFinset ω₁ (eP _).2 (eP _).2
      (eP.strictMono (Fin.rev_lt_rev.mpr hab))
  have hsm₂ : StrictMono φ₂ := fun _ _ hab ↦
    eV.symm.strictMono <| strictAntiOn_lrMinFinset ω₂ (hP ▸ (eP _).2) (hP ▸ (eP _).2)
      (eP.strictMono (Fin.rev_lt_rev.mpr hab))
  have hφ : φ₁ = φ₂ := hsm₁.eq_id.trans hsm₂.eq_id.symm
  intro p hp; let r := (eP.symm ⟨p, hp⟩).rev
  have hr : (eP r.rev).1 = p := by simp [r]
  simpa only [hr] using congrArg (fun x : V ↦ x.1) (eV.symm.injective (congrFun hφ r))

/-- Two permutations with identical left-to-right minimum positions and values have equal prefix
minima everywhere. -/
theorem prefixMin_eq_of_lrMinFinset_eq {ω₁ ω₂ : Perm (Fin n)}
    (hP : lrMinFinset ω₁ = lrMinFinset ω₂) (hV : (lrMinValFinset ω₁) = (lrMinValFinset ω₂))
    (i : Fin n) : (prefixMin ω₁) i = (prefixMin ω₂) i := by
  have hon := eq_on_lrMinFinset_of_lrMinValFinset_eq hP hV
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpi, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω₂) i
    rw [← hp_eq, ← hon p (hP.symm ▸ (mem_lrMinFinset ω₂ p).mpr hp)]; exact prefixMin_le_of_le ω₁ hpi
  · obtain ⟨p, hp, hpi, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω₁) i
    rw [← hp_eq, hon p ((mem_lrMinFinset ω₁ p).mpr hp)]; exact (prefixMin_le_of_le ω₂) hpi

private def replaceNonLRMin (ω : Perm (Fin n))
    (g : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ}) :
    Perm (Fin n) where
  toFun i :=
    if hi : ω.IsLRMin i then ω i
    else (g ⟨i, Finset.mem_compl.mpr ((mem_lrMinFinset ω i).not.mpr hi)⟩).1
  invFun v :=
    if hv : v ∈ (lrMinValFinset ω) then ω.symm v else (g.symm ⟨v, Finset.mem_compl.mpr hv⟩).1
  left_inv i := by
    by_cases hi : ω.IsLRMin i
    · simp [hi, ((apply_mem_lrMinValFinset_iff ω) i).mpr hi]
    · set x : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} :=
        ⟨i, Finset.mem_compl.mpr ((mem_lrMinFinset ω i).not.mpr hi)⟩
      simp [hi, Finset.mem_compl.mp (g x).2, x]
  right_inv v := by
    by_cases hv : v ∈ (lrMinValFinset ω)
    · have hi : ω.IsLRMin (ω.symm v) := by
        rw [← (apply_mem_lrMinValFinset_iff ω), ω.apply_symm_apply]; exact hv
      simp [hv, hi]
    · set y : {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ} := ⟨v, Finset.mem_compl.mpr hv⟩
      simp [hv, (mem_lrMinFinset ω _).not.mp (Finset.mem_compl.mp (g.symm y).2), y]

private lemma replaceNonLRMin_of_isLRMin (ω : Perm (Fin n))
    (g : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ})
    {i : Fin n} (hi : ω.IsLRMin i) : replaceNonLRMin ω g i = ω i := by simp [replaceNonLRMin, hi]
private lemma replaceNonLRMin_of_not_isLRMin (ω : Perm (Fin n))
    (g : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ})
    {i : Fin n} (hi : ¬ ω.IsLRMin i) :
    replaceNonLRMin ω g i =
      (g ⟨i, Finset.mem_compl.mpr ((mem_lrMinFinset ω i).not.mpr hi)⟩).1 := by
  simp [replaceNonLRMin, hi]

private lemma isLRMin_replaceNonLRMin_iff (ω : Perm (Fin n))
    (g : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ})
    (hg : ∀ x : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ}, (prefixMin ω) x.1 < (g x).1) (i : Fin n) :
    (replaceNonLRMin ω g).IsLRMin i ↔ ω.IsLRMin i := by
  constructor
  · intro h; by_contra hi
    obtain ⟨p, hp, hpi, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω) i
    have h1 := (isLRMin_def _ i).mp h p (lt_of_le_of_ne hpi fun heq ↦ hi (heq ▸ hp))
    rw [replaceNonLRMin_of_not_isLRMin ω g hi, replaceNonLRMin_of_isLRMin ω g hp, hp_eq] at h1
    exact absurd h1 (not_lt_of_gt (hg ⟨i, Finset.mem_compl.mpr ((mem_lrMinFinset ω i).not.mpr hi)⟩))
  · intro hi; refine (isLRMin_def _ i).mpr fun j hji ↦ ?_
    rw [replaceNonLRMin_of_isLRMin ω g hi]
    by_cases hj : ω.IsLRMin j
    · rw [replaceNonLRMin_of_isLRMin ω g hj]; exact (isLRMin_def ω i).mp hi j hji
    · rw [replaceNonLRMin_of_not_isLRMin ω g hj]
      obtain ⟨p, _, hpj, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω) j
      have h1 : ω i < ω p := (isLRMin_def ω i).mp hi p (lt_of_le_of_lt hpj hji)
      exact (hp_eq ▸ h1).trans (hg ⟨j, Finset.mem_compl.mpr ((mem_lrMinFinset ω j).not.mpr hj)⟩)

private lemma lrMinFinset_replaceNonLRMin (ω : Perm (Fin n))
    (g : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ})
    (hg : ∀ x : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ}, (prefixMin ω) x.1 < (g x).1) :
    lrMinFinset (replaceNonLRMin ω g) = lrMinFinset ω := by
  ext i; simp [isLRMin_replaceNonLRMin_iff ω g hg i]

private lemma lrMinValFinset_replaceNonLRMin (ω : Perm (Fin n))
    (g : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ})
    (hg : ∀ x : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ}, (prefixMin ω) x.1 < (g x).1) :
    (lrMinValFinset (replaceNonLRMin ω g)) = (lrMinValFinset ω) := by
  rw [lrMinValFinset_def, lrMinValFinset_def, lrMinFinset_replaceNonLRMin ω g hg]
  exact Finset.image_congr fun i hi ↦ replaceNonLRMin_of_isLRMin ω g ((mem_lrMinFinset ω i).mp hi)

private lemma card_compl_lrMinFinset_eq (ω : Perm (Fin n)) :
    (lrMinFinset ω)ᶜ.card = (lrMinValFinset ω)ᶜ.card := by
  rw [Finset.card_compl, Finset.card_compl, card_lrMinValFinset]

private lemma card_lt_prefixMin_compl (ω : Perm (Fin n)) (k : Fin (lrMinFinset ω)ᶜ.card) :
    k.val + 1 ≤
      ((lrMinValFinset ω)ᶜ.filter
        (fun v ↦ (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k).1 < v)).card := by
  let eS := (lrMinFinset ω)ᶜ.orderIsoOfFin rfl; let x := eS k
  let U := (Finset.Iic k).map (eS.toOrderEmbedding.trans (OrderEmbedding.subtype _)).toEmbedding
  have hU_card : U.card = k.val + 1 := by rw [Finset.card_map, Fin.card_Iic]
  have hsub : U.image ω ⊆ (lrMinValFinset ω)ᶜ.filter (fun v ↦ prefixMin ω x.1 < v) := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨_, hjU, rfl⟩
    rcases Finset.mem_map.mp hjU with ⟨r, hr, rfl⟩
    let y := eS r; have hyx : y.1 ≤ x.1 := eS.monotone (Finset.mem_Iic.mp hr)
    have hy_not : ¬ ω.IsLRMin y.1 := (mem_lrMinFinset ω y.1).not.mp (Finset.mem_compl.mp y.2)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr (((apply_mem_lrMinValFinset_iff ω) y.1).not.mpr hy_not),
        ((prefixMin_anti ω) hyx).trans_lt (((prefixMin_lt_iff_not_isLRMin ω) y.1).mpr hy_not)⟩
  rw [← hU_card, ← Finset.card_image_of_injective U ω.injective]; exact Finset.card_le_card hsub

private def decNonLRMinEquiv (ω : Perm (Fin n)) :
    {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ} :=
  (((lrMinFinset ω)ᶜ.orderIsoOfFin rfl).symm.toEquiv.trans Fin.revPerm).trans
    ((finCongr (card_compl_lrMinFinset_eq ω)).trans ((lrMinValFinset ω)ᶜ.orderIsoOfFin rfl).toEquiv)

private lemma decNonLRMinEquiv_strictAnti (ω : Perm (Fin n)) :
    StrictAnti (decNonLRMinEquiv ω) := fun _ _ hxy ↦
  ((lrMinValFinset ω)ᶜ.orderIsoOfFin rfl).strictMono
    ((Fin.castOrderIso (card_compl_lrMinFinset_eq ω)).strictMono
      (Fin.rev_lt_rev.mpr (((lrMinFinset ω)ᶜ.orderIsoOfFin rfl).symm.strictMono hxy)))

private lemma prefixMin_lt_decNonLRMinEquiv (ω : Perm (Fin n))
    (x : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ}) :
    (prefixMin ω) x.1 < (decNonLRMinEquiv ω x).1 := by
  let eS := (lrMinFinset ω)ᶜ.orderIsoOfFin rfl; let eT := (lrMinValFinset ω)ᶜ.orderIsoOfFin rfl
  let k := eS.symm x; have hxk : eS k = x := eS.apply_symm_apply x
  by_contra! hle
  have h1 := card_lt_prefixMin_compl ω k
  change k.val + 1 ≤ ((lrMinValFinset ω)ᶜ.filter (fun v ↦ (prefixMin ω) (eS k).1 < v)).card at h1
  rw [hxk] at h1
  let rT : Fin (lrMinValFinset ω)ᶜ.card := k.rev.cast (card_compl_lrMinFinset_eq ω)
  have hg_eq : decNonLRMinEquiv ω x = eT rT := rfl
  have hsub : (lrMinValFinset ω)ᶜ.filter (fun v ↦ (prefixMin ω) x.1 < v) ⊆
      (Finset.Ioi rT).map (eT.toOrderEmbedding.trans (OrderEmbedding.subtype _)).toEmbedding :=
    fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hvT, hlt⟩
      let q := eT.symm ⟨v, hvT⟩
      have hqv : (eT q).1 = v := congrArg Subtype.val (eT.apply_symm_apply ⟨v, hvT⟩)
      have hgt : (eT rT).1 < (eT q).1 := by rw [← hg_eq, hqv]; exact hle.trans_lt hlt
      exact Finset.mem_map.mpr ⟨q, Finset.mem_Ioi.mpr (eT.lt_iff_lt.mp hgt), hqv⟩
  have h2 := Finset.card_le_card hsub; rw [Finset.card_map, Fin.card_Ioi] at h2
  have hrT : rT.val = (lrMinFinset ω)ᶜ.card - (k.val + 1) := Fin.val_rev k
  have := card_compl_lrMinFinset_eq ω; have := k.isLt; omega

/-- **Simion–Schmidt `123`-completion**: computable map sending `ω : Perm (Fin n)` to the unique
`123`-avoiding permutation sharing `ω`'s left-to-right minimum positions and values, obtained by
sorting non-LR-minimum values in strictly decreasing order across non-LR-minimum positions. -/
def simionSchmidtTo123 (ω : Perm (Fin n)) : Perm (Fin n) := replaceNonLRMin ω (decNonLRMinEquiv ω)
private lemma simionSchmidtTo123_def (ω : Perm (Fin n)) :
    (simionSchmidtTo123 ω) = replaceNonLRMin ω (decNonLRMinEquiv ω) := rfl
@[simp, grind =] theorem lrMinFinset_simionSchmidtTo123 (ω : Perm (Fin n)) :
    lrMinFinset (simionSchmidtTo123 ω) = lrMinFinset ω :=
  lrMinFinset_replaceNonLRMin ω (decNonLRMinEquiv ω) (prefixMin_lt_decNonLRMinEquiv ω)
@[simp, grind =] theorem lrMinValFinset_simionSchmidtTo123 (ω : Perm (Fin n)) :
    (lrMinValFinset (simionSchmidtTo123 ω)) = (lrMinValFinset ω) :=
  lrMinValFinset_replaceNonLRMin ω (decNonLRMinEquiv ω) (prefixMin_lt_decNonLRMinEquiv ω)

/-- `(simionSchmidtTo123 ω)` avoids `123`. -/
theorem avoidsPattern_perm123_simionSchmidtTo123 (ω : Perm (Fin n)) :
    (simionSchmidtTo123 ω).AvoidsPattern PatternPerm.perm123 := by
  rw [← avoids123_iff_avoidsPattern_perm123, avoids123_iff_strictAntiOn_compl_lrMinFinset,
    lrMinFinset_simionSchmidtTo123]
  intro a ha b hb hab
  have ha' : ¬ ω.IsLRMin a := by simpa [Set.mem_compl_iff] using ha
  have hb' : ¬ ω.IsLRMin b := by simpa [Set.mem_compl_iff] using hb
  rw [simionSchmidtTo123_def, replaceNonLRMin_of_not_isLRMin ω _ ha',
    replaceNonLRMin_of_not_isLRMin ω _ hb']
  exact Subtype.coe_lt_coe.mpr (decNonLRMinEquiv_strictAnti ω hab)

/-- Any `123`-avoiding permutation with the same left-to-right minimum positions and values as `ω`
equals `(simionSchmidtTo123 ω)`. -/
theorem eq_simionSchmidtTo123_of_avoidsPattern_perm123 {ω ω' : Perm (Fin n)}
    (hω' : ω'.AvoidsPattern PatternPerm.perm123) (hP : lrMinFinset ω' = lrMinFinset ω)
    (hV : (lrMinValFinset ω') = (lrMinValFinset ω)) : ω' = (simionSchmidtTo123 ω) := by
  have h1 : ω'.Avoids123 := (avoids123_iff_avoidsPattern_perm123 ω').mpr hω'
  have h2 : (simionSchmidtTo123 ω).Avoids123 :=
    (avoids123_iff_avoidsPattern_perm123 _).mpr (avoidsPattern_perm123_simionSchmidtTo123 ω)
  have hP' : lrMinFinset ω' = lrMinFinset (simionSchmidtTo123 ω) :=
    hP.trans (lrMinFinset_simionSchmidtTo123 ω).symm
  have hV' : (lrMinValFinset ω') = (lrMinValFinset (simionSchmidtTo123 ω)) :=
    hV.trans (lrMinValFinset_simionSchmidtTo123 ω).symm
  exact h1.eq_of_lrMinFinset_eq h2 hP' (eq_on_lrMinFinset_of_lrMinValFinset_eq hP' hV')

private lemma filter_gt_prefixMin_nonempty (ω : Perm (Fin n)) (k : Fin (lrMinFinset ω)ᶜ.card)
    {rem : Finset (Fin n)} (hsub : rem ⊆ (lrMinValFinset ω)ᶜ)
    (hcard : rem.card = (lrMinFinset ω)ᶜ.card - k.val) :
    (rem.filter (fun v ↦ (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k).1 < v)).Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hA_sub : (lrMinValFinset ω)ᶜ.filter
      (fun v ↦ (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k).1 < v) ⊆
      (lrMinValFinset ω)ᶜ \ rem := fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hvT, hlt⟩
    refine Finset.mem_sdiff.mpr ⟨hvT, fun hv_rem ↦ ?_⟩
    have hmem : v ∈ rem.filter
        (fun u ↦ (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k).1 < u) :=
      Finset.mem_filter.mpr ⟨hv_rem, hlt⟩
    rw [hempty] at hmem; exact Finset.notMem_empty v hmem
  have h1 := card_lt_prefixMin_compl ω k; have h2 := Finset.card_le_card hA_sub
  rw [Finset.card_sdiff_of_subset hsub, ← card_compl_lrMinFinset_eq ω, hcard] at h2
  have := k.isLt; omega

private def greedyRem132 (ω : Perm (Fin n)) :
    (t : ℕ) → t ≤ (lrMinFinset ω)ᶜ.card →
      {rem : Finset (Fin n) // rem ⊆ (lrMinValFinset ω)ᶜ ∧ rem.card = (lrMinFinset ω)ᶜ.card - t}
  | 0, _ => ⟨(lrMinValFinset ω)ᶜ, Finset.Subset.rfl, (card_compl_lrMinFinset_eq ω).symm⟩
  | t + 1, ht =>
    let prev := greedyRem132 ω t (Nat.le_of_succ_le ht)
    let hne := filter_gt_prefixMin_nonempty ω ⟨t, ht⟩ prev.2.1 prev.2.2
    let v := (prev.1.filter
      (fun u ↦ (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl ⟨t, ht⟩).1 < u)).min' hne
    have hv : v ∈ prev.1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    ⟨prev.1.erase v, (Finset.erase_subset v prev.1).trans prev.2.1, by
      rw [Finset.card_erase_of_mem hv, prev.2.2]; omega⟩

private def greedyVal132 (ω : Perm (Fin n)) (k : Fin (lrMinFinset ω)ᶜ.card) : Fin n :=
  let prev := greedyRem132 ω k.val k.isLt.le
  (prev.1.filter (fun v ↦ (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k).1 < v)).min'
    (filter_gt_prefixMin_nonempty ω k prev.2.1 prev.2.2)
private lemma greedyVal132_mem_rem (ω : Perm (Fin n)) (k : Fin (lrMinFinset ω)ᶜ.card) :
    greedyVal132 ω k ∈ (greedyRem132 ω k.val k.isLt.le).1 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
private lemma prefixMin_lt_greedyVal132 (ω : Perm (Fin n)) (k : Fin (lrMinFinset ω)ᶜ.card) :
    (prefixMin ω) ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k).1 < greedyVal132 ω k :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
private lemma greedyRem132_succ_eq (ω : Perm (Fin n)) (k : Fin (lrMinFinset ω)ᶜ.card) :
    (greedyRem132 ω (k.val + 1) k.isLt).1 =
      (greedyRem132 ω k.val k.isLt.le).1.erase (greedyVal132 ω k) := rfl

private lemma greedyRem132_anti (ω : Perm (Fin n)) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ (lrMinFinset ω)ᶜ.card) :
    (greedyRem132 ω t₂ ht₂).1 ⊆ (greedyRem132 ω t₁ (h12.trans ht₂)).1 := by
  induction t₂ with
  | zero => have ht₁ := Nat.eq_zero_of_le_zero h12; subst ht₁; exact Finset.Subset.rfl
  | succ _ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (Finset.erase_subset _ _).trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le ht₂))

private lemma greedyVal132_mem_erase_of_lt (ω : Perm (Fin n)) {k₁ k₂ : Fin (lrMinFinset ω)ᶜ.card}
    (hk : k₁ < k₂) :
    greedyVal132 ω k₂ ∈ (greedyRem132 ω k₁.val k₁.isLt.le).1.erase (greedyVal132 ω k₁) := by
  rw [← greedyRem132_succ_eq ω k₁]
  exact greedyRem132_anti ω (Nat.succ_le_of_lt hk) k₂.isLt.le (greedyVal132_mem_rem ω k₂)

private lemma greedyVal132_injective (ω : Perm (Fin n)) :
    Function.Injective (greedyVal132 ω) := fun k₁ k₂ heq ↦ by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq.symm (Finset.mem_erase.mp (greedyVal132_mem_erase_of_lt ω hlt)).1
  · rfl
  · exact absurd heq (Finset.mem_erase.mp (greedyVal132_mem_erase_of_lt ω hgt)).1

private def greedyNonLRMinEquiv (ω : Perm (Fin n)) :
    {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} ≃ {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ} :=
  let m := (lrMinFinset ω)ᶜ.card
  let toT : Fin m → {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ} := fun k ↦
    ⟨greedyVal132 ω k, (greedyRem132 ω k.val k.isLt.le).2.1 (greedyVal132_mem_rem ω k)⟩
  have htoT_inj : Function.Injective toT := fun _ _ h ↦
    greedyVal132_injective ω (congrArg Subtype.val h)
  have htoT_surj : Function.Surjective toT := by
    have hcard : Fintype.card (Fin m) = Fintype.card {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ} := by
      rw [Fintype.card_fin, Fintype.card_coe]; exact card_compl_lrMinFinset_eq ω
    exact ((Fintype.bijective_iff_injective_and_card toT).mpr ⟨htoT_inj, hcard⟩).2
  have hfilt_pos : ∀ y : {v : Fin n // v ∈ (lrMinValFinset ω)ᶜ},
      0 < ((List.finRange m).filter (fun k ↦ decide (toT k = y))).length := fun y ↦ by
    obtain ⟨k, hk⟩ := htoT_surj y
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hk⟩)
  (((lrMinFinset ω)ᶜ.orderIsoOfFin rfl).symm.toEquiv).trans
    { toFun := toT
      invFun := fun y ↦ ((List.finRange m).filter (fun k ↦ decide (toT k = y)))[0]'(hfilt_pos y)
      left_inv := fun k ↦ htoT_inj <|
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos (toT k)))).2
      right_inv := fun y ↦
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos y))).2 }

private lemma greedyNonLRMinEquiv_orderIsoOfFin (ω : Perm (Fin n))
    (k : Fin (lrMinFinset ω)ᶜ.card) :
    (greedyNonLRMinEquiv ω ((lrMinFinset ω)ᶜ.orderIsoOfFin rfl k)).1 = greedyVal132 ω k := by
  simp [greedyNonLRMinEquiv]

private lemma prefixMin_lt_greedyNonLRMinEquiv (ω : Perm (Fin n))
    (x : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ}) :
    (prefixMin ω) x.1 < (greedyNonLRMinEquiv ω x).1 := by
  let eS := (lrMinFinset ω)ᶜ.orderIsoOfFin rfl; let k := eS.symm x
  rw [← eS.apply_symm_apply x, greedyNonLRMinEquiv_orderIsoOfFin]
  exact prefixMin_lt_greedyVal132 ω k

/-- **Simion–Schmidt `132`-completion**: computable map sending `ω : Perm (Fin n)` to the unique
`132`-avoiding permutation sharing `ω`'s left-to-right minimum positions and values, assigning
left-to-right at each non-LR-minimum position `i` the minimum remaining value exceeding
`(prefixMin ω) i`. -/
def simionSchmidtTo132 (ω : Perm (Fin n)) : Perm (Fin n) :=
  replaceNonLRMin ω (greedyNonLRMinEquiv ω)
private lemma simionSchmidtTo132_def (ω : Perm (Fin n)) :
    (simionSchmidtTo132 ω) = replaceNonLRMin ω (greedyNonLRMinEquiv ω) := rfl
@[simp, grind =] theorem lrMinFinset_simionSchmidtTo132 (ω : Perm (Fin n)) :
    lrMinFinset (simionSchmidtTo132 ω) = lrMinFinset ω :=
  lrMinFinset_replaceNonLRMin ω (greedyNonLRMinEquiv ω) (prefixMin_lt_greedyNonLRMinEquiv ω)
@[simp, grind =] theorem lrMinValFinset_simionSchmidtTo132 (ω : Perm (Fin n)) :
    (lrMinValFinset (simionSchmidtTo132 ω)) = (lrMinValFinset ω) :=
  lrMinValFinset_replaceNonLRMin ω (greedyNonLRMinEquiv ω) (prefixMin_lt_greedyNonLRMinEquiv ω)

/-- `(simionSchmidtTo132 ω)` avoids `132`. -/
theorem avoidsPattern_perm132_simionSchmidtTo132 (ω : Perm (Fin n)) :
    (simionSchmidtTo132 ω).AvoidsPattern PatternPerm.perm132 := by
  let ω' := (simionSchmidtTo132 ω); let eS := (lrMinFinset ω)ᶜ.orderIsoOfFin rfl
  have hP : lrMinFinset ω' = lrMinFinset ω := (lrMinFinset_simionSchmidtTo132 ω)
  have hV : (lrMinValFinset ω') = (lrMinValFinset ω) := (lrMinValFinset_simionSchmidtTo132 ω)
  have hpmin : ∀ i, (prefixMin ω') i = (prefixMin ω) i := prefixMin_eq_of_lrMinFinset_eq hP hV
  refine (avoidsPattern_perm132_iff ω').mpr fun a b c hab hbc ⟨hac, hcb⟩ ↦ ?_
  obtain ⟨p, _, hpa, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω') a
  have hpb : p < b := lt_of_le_of_lt hpa hab; have hpc : p < c := hpb.trans hbc
  have hωpc : ω' p < ω' c := (hp_eq ▸ (prefixMin_le_self ω') a).trans_lt hac
  have hb_not : ¬ ω'.IsLRMin b := fun h ↦ (hωpc.trans hcb).not_gt ((isLRMin_def ω' b).mp h p hpb)
  have hc_not : ¬ ω'.IsLRMin c := fun h ↦ hωpc.not_gt ((isLRMin_def ω' c).mp h p hpc)
  have hb_not_ω : ¬ ω.IsLRMin b :=
    (mem_lrMinFinset ω b).not.mp (hP ▸ (mem_lrMinFinset ω' b).not.mpr hb_not)
  have hc_not_ω : ¬ ω.IsLRMin c :=
    (mem_lrMinFinset ω c).not.mp (hP ▸ (mem_lrMinFinset ω' c).not.mpr hc_not)
  let xb : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} :=
    ⟨b, Finset.mem_compl.mpr ((mem_lrMinFinset ω b).not.mpr hb_not_ω)⟩
  let xc : {i : Fin n // i ∈ (lrMinFinset ω)ᶜ} :=
    ⟨c, Finset.mem_compl.mpr ((mem_lrMinFinset ω c).not.mpr hc_not_ω)⟩
  let kb := eS.symm xb; let kc := eS.symm xc
  have hxb_eq : eS kb = xb := eS.apply_symm_apply xb
  have hxc_eq : eS kc = xc := eS.apply_symm_apply xc
  have hωb_eq : ω' b = greedyVal132 ω kb := by
    change replaceNonLRMin ω (greedyNonLRMinEquiv ω) b = _
    rw [replaceNonLRMin_of_not_isLRMin ω _ hb_not_ω]
    change (greedyNonLRMinEquiv ω xb).1 = _; rw [← hxb_eq, greedyNonLRMinEquiv_orderIsoOfFin]
  have hωc_eq : ω' c = greedyVal132 ω kc := by
    change replaceNonLRMin ω (greedyNonLRMinEquiv ω) c = _
    rw [replaceNonLRMin_of_not_isLRMin ω _ hc_not_ω]
    change (greedyNonLRMinEquiv ω xc).1 = _; rw [← hxc_eq, greedyNonLRMinEquiv_orderIsoOfFin]
  have hc_rem : greedyVal132 ω kc ∈ (greedyRem132 ω kb.val kb.isLt.le).1 :=
    Finset.mem_of_mem_erase (greedyVal132_mem_erase_of_lt ω (eS.symm.strictMono hbc))
  have hc_gt : (prefixMin ω) (eS kb).1 < greedyVal132 ω kc := by
    rw [hxb_eq]; change (prefixMin ω) b < _; rw [← hpmin b, ← hωc_eq]
    exact ((prefixMin_anti ω') hab.le).trans_lt (hp_eq ▸ hωpc)
  have hle : greedyVal132 ω kb ≤ greedyVal132 ω kc :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc_rem, hc_gt⟩)
  rw [← hωb_eq, ← hωc_eq] at hle; exact hcb.not_ge hle

/-- Any `132`-avoiding permutation with the same left-to-right minimum positions and values as `ω`
equals `(simionSchmidtTo132 ω)`. -/
theorem eq_simionSchmidtTo132_of_avoidsPattern_perm132 {ω ω₁ : Perm (Fin n)}
    (hω₁ : ω₁.AvoidsPattern PatternPerm.perm132) (hP : lrMinFinset ω₁ = lrMinFinset ω)
    (hV : (lrMinValFinset ω₁) = (lrMinValFinset ω)) : ω₁ = (simionSchmidtTo132 ω) := by
  let eS := (lrMinFinset ω)ᶜ.orderIsoOfFin rfl
  have hon := eq_on_lrMinFinset_of_lrMinValFinset_eq hP hV
  have hpmin : ∀ i, (prefixMin ω₁) i = (prefixMin ω) i := prefixMin_eq_of_lrMinFinset_eq hP hV
  have hstep : ∀ (t : ℕ) (ht : t < (lrMinFinset ω)ᶜ.card),
      ω₁ (eS ⟨t, ht⟩).1 = greedyVal132 ω ⟨t, ht⟩ := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht; let k : Fin (lrMinFinset ω)ᶜ.card := ⟨t, ht⟩; let b := (eS k).1
      have hb_not_ω : ¬ ω.IsLRMin b := (mem_lrMinFinset ω b).not.mp (Finset.mem_compl.mp (eS k).2)
      have hb_not₁ : ¬ ω₁.IsLRMin b :=
        (mem_lrMinFinset ω₁ b).not.mp (hP.symm ▸ (mem_lrMinFinset ω b).not.mpr hb_not_ω)
      have hrem_mem : ∀ (u : Fin n), u ∈ (lrMinValFinset ω)ᶜ →
          (∀ (r : ℕ) (hr : r < t), u ≠ greedyVal132 ω ⟨r, hr.trans ht⟩) →
          u ∈ (greedyRem132 ω t ht.le).1 := fun u huT hne_prev ↦ by
        have hrec : ∀ (s : ℕ) (hs : s ≤ t), u ∈ (greedyRem132 ω s (hs.trans ht.le)).1 := by
          intro s; induction s with
          | zero => intro _; exact huT
          | succ r ihr =>
            intro hsr; rw [greedyRem132_succ_eq ω ⟨r, Nat.lt_of_lt_of_le hsr ht.le⟩]
            exact Finset.mem_erase.mpr ⟨hne_prev r hsr, ihr (Nat.le_of_succ_le hsr)⟩
        exact hrec t le_rfl
      have hω₁b_T : ω₁ b ∈ (lrMinValFinset ω)ᶜ :=
        hV ▸ Finset.mem_compl.mpr (((apply_mem_lrMinValFinset_iff ω₁) b).not.mpr hb_not₁)
      have hω₁b_rem : ω₁ b ∈ (greedyRem132 ω k.val k.isLt.le).1 :=
        hrem_mem (ω₁ b) hω₁b_T fun r hr heq ↦
          (eS.strictMono (show (⟨r, hr.trans ht⟩ : Fin _) < k from hr)).ne
            (Subtype.ext (ω₁.injective (heq.trans (ih r hr (hr.trans ht)).symm)).symm)
      have hω₁b_gt : (prefixMin ω) b < ω₁ b :=
        hpmin b ▸ ((prefixMin_lt_iff_not_isLRMin ω₁) b).mpr hb_not₁
      rcases eq_or_lt_of_le (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hω₁b_rem, hω₁b_gt⟩)) with
          heq | hlt
      · exact heq.symm
      · exfalso
        let v := greedyVal132 ω k; have hlt' : v < ω₁ b := hlt
        have hv_T : v ∈ (lrMinValFinset ω₁)ᶜ :=
          hV.symm ▸ (greedyRem132 ω k.val k.isLt.le).2.1 (greedyVal132_mem_rem ω k)
        let c := ω₁.symm v; have hω₁c : ω₁ c = v := ω₁.apply_symm_apply v
        have hc_not₁ : ¬ ω₁.IsLRMin c := by
          rw [← (apply_mem_lrMinValFinset_iff ω₁), hω₁c]; exact Finset.mem_compl.mp hv_T
        have hc_mem : c ∈ (lrMinFinset ω)ᶜ :=
          hP ▸ Finset.mem_compl.mpr ((mem_lrMinFinset ω₁ c).not.mpr hc_not₁)
        let kc := eS.symm ⟨c, hc_mem⟩
        have hkc_eq : (eS kc).1 = c := congrArg Subtype.val (eS.apply_symm_apply ⟨c, hc_mem⟩)
        rcases lt_trichotomy kc k with hkc_lt | hkc_k | hkc_gt
        · have hprev := ih kc.val hkc_lt kc.isLt
          have hkc_eta : (⟨kc.val, kc.isLt⟩ : Fin _) = kc := rfl
          rw [hkc_eta, hkc_eq, hω₁c] at hprev
          exact hkc_lt.ne (greedyVal132_injective ω hprev.symm)
        · have hbc : c = b := by rw [← hkc_eq, hkc_k]
          rw [← hbc, hω₁c] at hlt'; exact lt_irrefl v hlt'
        · have hbc : b < c := hkc_eq ▸ eS.strictMono hkc_gt
          obtain ⟨p, hp_lr, hpb, hp_eq⟩ := (exists_lrMin_eq_prefixMin ω₁) b
          have hpb_lt : p < b := lt_of_le_of_ne hpb fun heq ↦ hb_not₁ (heq ▸ hp_lr)
          have hpc : ω₁ p < ω₁ c := by
            rw [hp_eq, hpmin b, hω₁c]; exact prefixMin_lt_greedyVal132 ω k
          exact (avoidsPattern_perm132_iff ω₁).mp hω₁ p b c hpb_lt hbc ⟨hpc, by rwa [hω₁c]⟩
  ext i; by_cases hi : ω.IsLRMin i
  · rw [hon i (hP.symm ▸ (mem_lrMinFinset ω i).mpr hi), simionSchmidtTo132_def,
      replaceNonLRMin_of_isLRMin ω _ hi]
  · let xi : {j : Fin n // j ∈ (lrMinFinset ω)ᶜ} :=
      ⟨i, Finset.mem_compl.mpr ((mem_lrMinFinset ω i).not.mpr hi)⟩
    let k := eS.symm xi; have hkx : eS k = xi := eS.apply_symm_apply xi
    have h1 := hstep k.val k.isLt; have hk_eta : (⟨k.val, k.isLt⟩ : Fin _) = k := rfl
    rw [hk_eta, hkx] at h1; change (ω₁ xi.1).val = ((simionSchmidtTo132 ω) i).val
    rw [h1, simionSchmidtTo132_def, replaceNonLRMin_of_not_isLRMin ω _ hi]
    change (greedyVal132 ω k).val = (greedyNonLRMinEquiv ω xi).1.val
    rw [← hkx, greedyNonLRMinEquiv_orderIsoOfFin]

/-- **Simion–Schmidt bijection**: explicit computable bijection between `132`-avoiding and
`123`-avoiding permutations of `Fin n`, preserving both left-to-right minimum positions and
left-to-right minimum values. -/
def avoids132Equiv123 (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123} where
  toFun x := ⟨(simionSchmidtTo123 x.1), (avoidsPattern_perm123_simionSchmidtTo123 x.1)⟩
  invFun y := ⟨(simionSchmidtTo132 y.1), (avoidsPattern_perm132_simionSchmidtTo132 y.1)⟩
  left_inv x := Subtype.ext <| (eq_simionSchmidtTo132_of_avoidsPattern_perm132 x.2
    (lrMinFinset_simionSchmidtTo123 x.1).symm (lrMinValFinset_simionSchmidtTo123 x.1).symm).symm
  right_inv y := Subtype.ext <| (eq_simionSchmidtTo123_of_avoidsPattern_perm123 y.2
    (lrMinFinset_simionSchmidtTo132 y.1).symm (lrMinValFinset_simionSchmidtTo132 y.1).symm).symm
@[simp, grind =] theorem avoids132Equiv123_apply (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132}) :
    (avoids132Equiv123 n x).1 = (simionSchmidtTo123 x.1) := by rfl
@[simp, grind =] theorem avoids132Equiv123_symm_apply (n : ℕ)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123}) :
    ((avoids132Equiv123 n).symm y).1 = (simionSchmidtTo132 y.1) := by rfl
/-- `avoids132Equiv123` preserves left-to-right minimum positions. -/
@[grind =] theorem lrMinFinset_avoids132Equiv123 (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132}) :
    lrMinFinset (avoids132Equiv123 n x).1 = lrMinFinset x.1 := (lrMinFinset_simionSchmidtTo123 x.1)
/-- `avoids132Equiv123` preserves left-to-right minimum values. -/
@[grind =] theorem lrMinValFinset_avoids132Equiv123 (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm132}) :
    (lrMinValFinset (avoids132Equiv123 n x).1) = (lrMinValFinset x.1) :=
  (lrMinValFinset_simionSchmidtTo123 x.1)

/-- **Simion–Schmidt `123`-avoidance Catalan theorem**: the number of `123`-avoiding permutations
of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm123_eq_catalan (n : ℕ) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123)).card =
      catalan n := by
  rw [← card_avoidsPattern_perm132_eq_catalan n, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (avoids132Equiv123 n)).symm

/-- The number of `321`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm321_eq_catalan (n : ℕ) :
    (Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm321)).card =
      catalan n := by
  rw [← PatternPerm.reverse_perm123, card_avoidsPattern_reverse,
    card_avoidsPattern_perm123_eq_catalan]

end SimionSchmidt


/-! ### Unified length-3 Catalan enumeration and Wilf-equivalence -/


/-- `132` and `123` are `(lrMinFinset, lrMinValFinset)`-refined Wilf-equivalent via the
Simion–Schmidt bijection. -/
theorem isStatWilfEquivalent_lrMin_perm132_perm123 :
    PatternPerm.IsStatWilfEquivalent (fun _ ω ↦ (Equiv.Perm.lrMinFinset ω, lrMinValFinset ω))
      PatternPerm.perm132 PatternPerm.perm123 :=
  PatternPerm.isStatWilfEquivalent_of_equiv avoids132Equiv123 fun n ω ↦
    Prod.ext (lrMinFinset_avoids132Equiv123 n ω)
      (lrMinValFinset_avoids132Equiv123 n ω)

/-- **Unified length-3 Catalan theorem**: for every permutation pattern `τ` of size `3` and every
`n : ℕ`, the number of `τ`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_eq_catalan_of_size_eq_three {τ : PatternPerm} (hτ : τ.size = 3)
    (n : ℕ) :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern τ)).card = catalan n := by
  rcases PatternPerm.eq_of_size_eq_three hτ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_avoidsPattern_perm123_eq_catalan n
  · exact card_avoidsPattern_perm132_eq_catalan n
  · exact card_avoidsPattern_perm213_eq_catalan n
  · exact card_avoidsPattern_perm231_eq_catalan n
  · exact card_avoidsPattern_perm312_eq_catalan n
  · exact card_avoidsPattern_perm321_eq_catalan n

/-- Any two permutation patterns `σ` and `τ` of size `3` are Wilf-equivalent. -/
theorem isWilfEquivalent_of_size_eq_three {σ τ : PatternPerm} (hσ : σ.size = 3) (hτ : τ.size = 3) :
    σ.IsWilfEquivalent τ := fun n ↦
  (card_avoidsPattern_eq_catalan_of_size_eq_three hσ n).trans
    (card_avoidsPattern_eq_catalan_of_size_eq_three hτ n).symm


/-! ### Concrete Catalan and Simion–Schmidt witnesses -/


/-- Exact `n = 4` Catalan evaluation: `catalan 4 = 14`, with `14` permutations in `Perm (Fin 4)`
avoiding `132` and `14` avoiding `123` (out of `24`). -/
theorem catalan_four_witness :
    catalan 4 = 14 ∧
      (Finset.univ.filter (fun ω : Perm (Fin 4) ↦ ω.AvoidsPattern PatternPerm.perm132)).card = 14 ∧
      (Finset.univ.filter (fun ω : Perm (Fin 4) ↦ ω.AvoidsPattern PatternPerm.perm123)).card = 14 :=
  ⟨by simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose], by decide, by decide⟩

/-- Nontrivial evaluations of the Simion–Schmidt bijection `avoids132Equiv123`:
on `Fin 3`, `avoids132Equiv123 3` sends `1` (`123`) to `swap 1 2` (`132`); on `Fin 4`,
`avoids132Equiv123 4` sends `swap 0 1` (`2134`) to `swap 0 1 * swap 2 3` (`2143`). -/
theorem simionSchmidt_witness_fin3_and_fin4 :
    (avoids132Equiv123 3 ⟨1, by decide⟩).1 = Equiv.swap (1 : Fin 3) 2 ∧
      ((avoids132Equiv123 3).symm ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩).1 = 1 ∧
      (avoids132Equiv123 4 ⟨Equiv.swap (0 : Fin 4) 1, by decide⟩).1 =
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by
  let p132 : Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  let p2143 : Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
  have hP3 : lrMinFinset p132 = lrMinFinset (1 : Perm (Fin 3)) := by
    ext i; rw [mem_lrMinFinset, mem_lrMinFinset, isLRMin_def, isLRMin_def]; fin_cases i <;> decide
  have hV3 : (lrMinValFinset p132) = (lrMinValFinset (1 : Perm (Fin 3))) := by
    ext v; rw [mem_lrMinValFinset, mem_lrMinValFinset]; simp only [isLRMin_def]
    fin_cases v <;> decide
  have hP4 : lrMinFinset p2143 = lrMinFinset (Equiv.swap (0 : Fin 4) 1) := by
    ext i; rw [mem_lrMinFinset, mem_lrMinFinset, isLRMin_def, isLRMin_def]; fin_cases i <;> decide
  have hV4 : (lrMinValFinset p2143) = (lrMinValFinset (Equiv.swap (0 : Fin 4) 1)) := by
    ext v; rw [mem_lrMinValFinset, mem_lrMinValFinset]; simp only [isLRMin_def]
    fin_cases v <;> decide
  exact ⟨(eq_simionSchmidtTo123_of_avoidsPattern_perm123 (by decide) hP3 hV3).symm,
    (eq_simionSchmidtTo132_of_avoidsPattern_perm132 (by decide) hP3.symm hV3.symm).symm,
    (eq_simionSchmidtTo123_of_avoidsPattern_perm123 (by decide) hP4 hV4).symm⟩

end Papers.arxiv_2102_03867
