module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Digits.Defs

/-!
# Self-Similar 3D Curve for the Theorem 1 Cell (1, 3) Asymptotic Counterexample

Construction of a self-similar fractal curve `curvePhi : (ℕ → Fin 95) → (Fin 3 → ℝ)` mapping the
Cantor space of base-`95` digit streams into `[0, 1]^3`, together with the base-`95` real-value
map `streamVal : (ℕ → Fin 95) → ℝ`. Because `95 > 9^2 = 81` and the `95` level-1 subcubes of side
`1 / 9` form a non-self-touching corner-to-corner chain, `streamVal` descends cleanly to `curveSet`
(`curvePhi w = curvePhi w' → streamVal w = streamVal w'`) and satisfies the quadratic Whitney
condition `|streamVal w - streamVal w'| ≤ 6561 * ∑ d : Fin 3, (curvePhi w d - curvePhi w' d) ^ 2`.

This provides the compact critical arc in `EuclideanSpace ℝ (Fin 3)` used in
`Cell13Counterexample.lean` to construct an explicit `C^{1,1}` semi-concave objective refuting
Theorem 1 Cell (1, 3)'s unconditional `S(x^(k)) → 0` and limit-point stationarity claims.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2110_14759

/-- Base-`9` grid side divisor (`9`) for the 3D self-similar curve. -/
@[expose]
def snakeR : ℕ := 9

/-- Definitional unfolding of `snakeR`. -/
theorem snakeR_def : snakeR = 9 := rfl

/-- Number of subcubes (`95 > 9^2`) in the 3D self-similar curve. -/
@[expose]
def snakeN : ℕ := 95

/-- Definitional unfolding of `snakeN`. -/
theorem snakeN_def : snakeN = 95 := rfl

private def snakeCubeData : Vector (ℕ × ℕ × ℕ) 95 := #v[
  (0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 3, 1), (1, 4, 1), (1, 5, 1), (1, 6, 1), (1, 7, 1),
  (2, 7, 1), (3, 7, 1), (4, 7, 1), (4, 6, 1), (4, 5, 1), (4, 4, 1), (4, 3, 1), (4, 2, 1),
  (4, 1, 1), (5, 1, 1), (6, 1, 1), (7, 1, 1), (7, 2, 1), (7, 3, 1), (7, 4, 1), (6, 4, 1),
  (6, 4, 2), (6, 5, 2), (5, 5, 2), (5, 5, 3), (5, 6, 3), (4, 6, 3), (3, 6, 3), (2, 6, 3),
  (1, 6, 3), (1, 7, 3), (1, 7, 4), (1, 7, 5), (2, 7, 5), (2, 6, 5), (2, 5, 5), (2, 4, 5),
  (1, 4, 5), (1, 4, 4), (1, 3, 4), (1, 2, 4), (1, 1, 4), (1, 1, 5), (2, 1, 5), (3, 1, 5),
  (3, 2, 5), (3, 2, 4), (3, 2, 3), (3, 3, 3), (4, 3, 3), (5, 3, 3), (6, 3, 3), (6, 2, 3),
  (6, 1, 3), (7, 1, 3), (7, 1, 4), (7, 1, 5), (7, 2, 5), (6, 2, 5), (5, 2, 5), (5, 3, 5),
  (5, 4, 5), (4, 4, 5), (4, 4, 6), (4, 5, 6), (3, 5, 6), (3, 5, 7), (3, 6, 7), (2, 7, 7),
  (1, 7, 7), (1, 6, 7), (1, 5, 7), (1, 4, 7), (1, 3, 7), (1, 2, 7), (2, 2, 7), (3, 2, 7),
  (4, 2, 7), (5, 2, 7), (6, 2, 7), (6, 3, 7), (6, 4, 7), (6, 5, 7), (5, 6, 7), (5, 6, 6),
  (5, 6, 5), (5, 7, 5), (6, 7, 5), (7, 7, 5), (7, 7, 6), (7, 7, 7), (8, 8, 8)
]

private def snakeFlipData : Vector (Bool × Bool × Bool) 95 := #v[
  (false, false, false), (false, false, false), (true, false, true), (false, false, false),
  (true, false, true), (false, false, false), (true, false, true), (false, false, false),
  (false, true, true), (false, false, false), (false, true, true), (true, true, false),
  (false, true, true), (true, true, false), (false, true, true), (true, true, false),
  (false, true, true), (false, false, false), (false, true, true), (false, false, false),
  (true, false, true), (false, false, false), (true, false, true), (true, true, false),
  (false, false, false), (true, false, true), (true, true, false), (false, false, false),
  (true, false, true), (true, true, false), (true, false, true), (true, true, false),
  (true, false, true), (false, false, false), (true, true, false), (false, false, false),
  (false, true, true), (true, true, false), (false, true, true), (true, true, false),
  (true, false, true), (false, true, true), (true, true, false), (false, true, true),
  (true, true, false), (false, false, false), (false, true, true), (false, false, false),
  (true, false, true), (false, true, true), (true, false, true), (false, false, false),
  (false, true, true), (false, false, false), (false, true, true), (true, true, false),
  (false, true, true), (false, false, false), (true, true, false), (false, false, false),
  (true, false, true), (true, true, false), (true, false, true), (false, false, false),
  (true, false, true), (true, true, false), (false, false, false), (true, false, true),
  (true, true, false), (false, false, false), (true, false, true), (true, false, false),
  (true, true, true), (false, true, false), (true, true, true), (false, true, false),
  (true, true, true), (false, true, false), (false, false, true), (false, true, false),
  (false, false, true), (false, true, false), (false, false, true), (true, false, false),
  (false, false, true), (true, false, false), (true, false, true), (false, true, true),
  (true, false, true), (false, false, false), (false, true, true), (false, false, false),
  (true, true, false), (false, false, false), (false, false, false)
]

/-- Grid coordinate `0..8` of the `i`-th subcube along axis `d`. -/
def snakeCube (i : Fin 95) (d : Fin 3) : ℕ :=
  let t := snakeCubeData[i]
  match d with
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

/-- Local entry-corner reflection bit along axis `d` for the `i`-th subcube. -/
def snakeFlip (i : Fin 95) (d : Fin 3) : Bool :=
  let t := snakeFlipData[i]
  match d with
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

private def boolNat (b : Bool) : ℕ := if b then 1 else 0

private def boxLo81 (i : Fin 95) (kind : Fin 3) (d : Fin 3) : ℕ :=
  let c := snakeCube i d
  match kind with
  | ⟨0, _⟩ => 9 * c + 8 * boolNat (snakeFlip i d)
  | ⟨1, _⟩ => 9 * c + 1
  | ⟨2, _⟩ => 9 * c + 8 * boolNat (!(snakeFlip i d))

private def boxHi81 (i : Fin 95) (kind : Fin 3) (d : Fin 3) : ℕ :=
  let c := snakeCube i d
  match kind with
  | ⟨0, _⟩ => 9 * c + 8 * boolNat (snakeFlip i d) + 1
  | ⟨1, _⟩ => 9 * c + 8
  | ⟨2, _⟩ => 9 * c + 8 * boolNat (!(snakeFlip i d)) + 1

private def boxesSep (i j : Fin 95) (k1 k2 : Fin 3) (gap : ℕ) : Bool :=
  (List.finRange 3).any fun d ↦
    boxHi81 i k1 d + gap ≤ boxLo81 j k2 d || boxHi81 j k2 d + gap ≤ boxLo81 i k1 d

private lemma snakeCube_zero (d : Fin 3) : snakeCube 0 d = 0 := by
  revert d; decide

private lemma snakeCube_last (d : Fin 3) : snakeCube ⟨94, by omega⟩ d = 8 := by
  revert d; decide

private lemma snakeFlip_zero (d : Fin 3) : snakeFlip 0 d = false := by
  revert d; decide

private lemma snakeFlip_last (d : Fin 3) : snakeFlip ⟨94, by omega⟩ d = false := by
  revert d; decide

private lemma snakeCube_le_eight (i : Fin 95) (d : Fin 3) : snakeCube i d ≤ 8 := by
  revert i d; decide

private lemma snakeCube_le_seven_of_ne_last {i : Fin 95} (hi : i.1 ≠ 94) (d : Fin 3) :
    snakeCube i d ≤ 7 := by
  have h : ∀ j : Fin 95, j.1 ≠ 94 → ∀ d : Fin 3, snakeCube j d ≤ 7 := by decide
  exact h i hi d

private lemma one_le_snakeCube_of_ne_zero {i : Fin 95} (hi : i.1 ≠ 0) (d : Fin 3) :
    1 ≤ snakeCube i d := by
  have h : ∀ j : Fin 95, j.1 ≠ 0 → ∀ d : Fin 3, 1 ≤ snakeCube j d := by decide
  exact h i hi d

private lemma snake_corner_match :
    ∀ i : Fin 94, ∀ d : Fin 3,
      snakeCube ⟨i.1, by omega⟩ d + boolNat (!(snakeFlip ⟨i.1, by omega⟩ d)) =
        snakeCube ⟨i.1 + 1, by omega⟩ d + boolNat (snakeFlip ⟨i.1 + 1, by omega⟩ d) := by
  decide

private lemma snake_adj_ne :
    ∀ i : Fin 94, ∃ d : Fin 3,
      snakeCube ⟨i.1, by omega⟩ d ≠ snakeCube ⟨i.1 + 1, by omega⟩ d := by
  decide

private abbrev SnakeEntry := (ℕ × ℕ × ℕ) × (Bool × Bool × Bool)

private def snakeEntryList : List SnakeEntry :=
  List.zip snakeCubeData.toList snakeFlipData.toList

private lemma snakeEntryList_len : snakeEntryList.length = 95 := by decide

private lemma snakeEntryList_getElem (i : Fin 95) :
    snakeEntryList[i.1]'(by rw [snakeEntryList_len]; exact i.isLt) =
      (snakeCubeData[i], snakeFlipData[i]) := by
  simp only [snakeEntryList, List.getElem_zip]
  rfl

private def coordSep2 (c1 c2 : ℕ) (f1 f2 : Bool) : Bool :=
  c1 + 2 ≤ c2 || c2 + 2 ≤ c1 ||
  ((9 * c1 + 9 + 2 ≤ 9 * c2) || (9 * c2 + 9 + 2 ≤ 9 * c1)) ||
  let lo := fun (k : Fin 3) (c : ℕ) (f : Bool) ↦ match k with
    | ⟨0, _⟩ => 9 * c + 8 * boolNat f
    | ⟨1, _⟩ => 9 * c + 1
    | ⟨2, _⟩ => 9 * c + 8 * boolNat (!f)
  let hi := fun (k : Fin 3) (c : ℕ) (f : Bool) ↦ match k with
    | ⟨0, _⟩ => 9 * c + 8 * boolNat f + 1
    | ⟨1, _⟩ => 9 * c + 8
    | ⟨2, _⟩ => 9 * c + 8 * boolNat (!f) + 1
  (hi 0 c1 f1 + 2 ≤ lo 0 c2 f2 || hi 0 c2 f2 + 2 ≤ lo 0 c1 f1) &&
  (hi 0 c1 f1 + 2 ≤ lo 1 c2 f2 || hi 1 c2 f2 + 2 ≤ lo 0 c1 f1) &&
  (hi 0 c1 f1 + 2 ≤ lo 2 c2 f2 || hi 2 c2 f2 + 2 ≤ lo 0 c1 f1) &&
  (hi 1 c1 f1 + 2 ≤ lo 0 c2 f2 || hi 0 c2 f2 + 2 ≤ lo 1 c1 f1) &&
  (hi 1 c1 f1 + 2 ≤ lo 1 c2 f2 || hi 1 c2 f2 + 2 ≤ lo 1 c1 f1) &&
  (hi 1 c1 f1 + 2 ≤ lo 2 c2 f2 || hi 2 c2 f2 + 2 ≤ lo 1 c1 f1) &&
  (hi 2 c1 f1 + 2 ≤ lo 0 c2 f2 || hi 0 c2 f2 + 2 ≤ lo 2 c1 f1) &&
  (hi 2 c1 f1 + 2 ≤ lo 1 c2 f2 || hi 1 c2 f2 + 2 ≤ lo 2 c1 f1) &&
  (hi 2 c1 f1 + 2 ≤ lo 2 c2 f2 || hi 2 c2 f2 + 2 ≤ lo 2 c1 f1)

private def coordPairSep2 (a b : SnakeEntry) (k1 k2 : Fin 3) : Bool :=
  let lo := fun (k : Fin 3) (c : ℕ) (f : Bool) ↦ match k with
    | ⟨0, _⟩ => 9 * c + 8 * boolNat f
    | ⟨1, _⟩ => 9 * c + 1
    | ⟨2, _⟩ => 9 * c + 8 * boolNat (!f)
  let hi := fun (k : Fin 3) (c : ℕ) (f : Bool) ↦ match k with
    | ⟨0, _⟩ => 9 * c + 8 * boolNat f + 1
    | ⟨1, _⟩ => 9 * c + 8
    | ⟨2, _⟩ => 9 * c + 8 * boolNat (!f) + 1
  (hi k1 a.1.1 a.2.1 + 2 ≤ lo k2 b.1.1 b.2.1 ||
    hi k2 b.1.1 b.2.1 + 2 ≤ lo k1 a.1.1 a.2.1) ||
  (hi k1 a.1.2.1 a.2.2.1 + 2 ≤ lo k2 b.1.2.1 b.2.2.1 ||
    hi k2 b.1.2.1 b.2.2.1 + 2 ≤ lo k1 a.1.2.1 a.2.2.1) ||
  (hi k1 a.1.2.2 a.2.2.2 + 2 ≤ lo k2 b.1.2.2 b.2.2.2 ||
    hi k2 b.1.2.2 b.2.2.2 + 2 ≤ lo k1 a.1.2.2 a.2.2.2)

private def entrySep2 (a b : SnakeEntry) : Bool :=
  (a.1.1 + 2 ≤ b.1.1 || b.1.1 + 2 ≤ a.1.1 ||
   a.1.2.1 + 2 ≤ b.1.2.1 || b.1.2.1 + 2 ≤ a.1.2.1 ||
   a.1.2.2 + 2 ≤ b.1.2.2 || b.1.2.2 + 2 ≤ a.1.2.2) ||
  (coordPairSep2 a b 0 0 && coordPairSep2 a b 0 1 && coordPairSep2 a b 0 2 &&
   coordPairSep2 a b 1 0 && coordPairSep2 a b 1 1 && coordPairSep2 a b 1 2 &&
   coordPairSep2 a b 2 0 && coordPairSep2 a b 2 1 && coordPairSep2 a b 2 2)

private def checkAllRest2 (a : SnakeEntry) : List SnakeEntry → Bool
  | [] => true
  | b :: rest => entrySep2 a b && checkAllRest2 a rest

private def checkAll2 : List SnakeEntry → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkAllRest2 a rest && checkAll2 (b :: rest)

private lemma checkAll2_true : checkAll2 snakeEntryList = true := by decide +kernel

private lemma checkAllRest2_spec (a : SnakeEntry) (l : List SnakeEntry)
    (h : checkAllRest2 a l = true) (j : ℕ) (hj : j < l.length) :
    entrySep2 a l[j] = true := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    simp only [checkAllRest2, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j => exact ih h.2 j (by simpa using hj)

private lemma checkAll2_spec (l : List SnakeEntry) (h : checkAll2 l = true) (i j : ℕ)
    (hij : i + 2 ≤ j) (hj : j < l.length) :
    entrySep2 l[i] l[j] = true := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.length_cons, List.length_nil] at hj; omega
    | cons b rest' =>
      simp only [checkAll2, Bool.and_eq_true] at h
      cases i with
      | zero =>
        rcases j with _ | _ | j'
        · omega
        · omega
        · have h' := checkAllRest2_spec a rest' h.1 j'
            (by simp only [List.length_cons] at hj; omega)
          exact h'
      | succ i' =>
        rcases j with _ | j'
        · omega
        · exact ih h.2 i' j' (by omega) (by simp only [List.length_cons] at hj ⊢; omega)

private lemma coordPairSep2_of_cube_ge_two (a b : SnakeEntry) (k1 k2 : Fin 3)
    (h : a.1.1 + 2 ≤ b.1.1 ∨ b.1.1 + 2 ≤ a.1.1 ∨
         a.1.2.1 + 2 ≤ b.1.2.1 ∨ b.1.2.1 + 2 ≤ a.1.2.1 ∨
         a.1.2.2 + 2 ≤ b.1.2.2 ∨ b.1.2.2 + 2 ≤ a.1.2.2) :
    coordPairSep2 a b k1 k2 = true := by
  simp only [coordPairSep2, Bool.or_eq_true, decide_eq_true_eq]
  rcases h with hc | hc | hc | hc | hc | hc
  · left; left; left
    fin_cases k1 <;> fin_cases k2 <;>
      cases a.2.1 <;> cases b.2.1 <;> simp only [boolNat, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  · left; left; right
    fin_cases k1 <;> fin_cases k2 <;>
      cases a.2.1 <;> cases b.2.1 <;> simp only [boolNat, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  · left; right; left
    fin_cases k1 <;> fin_cases k2 <;>
      cases a.2.2.1 <;> cases b.2.2.1 <;> simp only [boolNat, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  · left; right; right
    fin_cases k1 <;> fin_cases k2 <;>
      cases a.2.2.1 <;> cases b.2.2.1 <;> simp only [boolNat, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  · right; left
    fin_cases k1 <;> fin_cases k2 <;>
      cases a.2.2.2 <;> cases b.2.2.2 <;> simp only [boolNat, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  · right; right
    fin_cases k1 <;> fin_cases k2 <;>
      cases a.2.2.2 <;> cases b.2.2.2 <;> simp only [boolNat, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma boxesSep_ge_two :
    ∀ i j : Fin 95, i.1 + 2 ≤ j.1 → ∀ k1 k2 : Fin 3, boxesSep i j k1 k2 2 = true := by
  intro i j hij k1 k2
  have h := checkAll2_spec snakeEntryList checkAll2_true i.1 j.1 hij
    (by rw [snakeEntryList_len]; exact j.isLt)
  rw [snakeEntryList_getElem i, snakeEntryList_getElem j] at h
  have hbox : ∀ a b : SnakeEntry, entrySep2 a b = true →
      coordPairSep2 a b k1 k2 = true := by
    intro a b hab
    simp only [entrySep2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    rcases hab with (((((hc | hc) | hc) | hc) | hc) | hc) | h9
    · exact coordPairSep2_of_cube_ge_two a b k1 k2 (Or.inl hc)
    · exact coordPairSep2_of_cube_ge_two a b k1 k2 (Or.inr (Or.inl hc))
    · exact coordPairSep2_of_cube_ge_two a b k1 k2 (Or.inr (Or.inr (Or.inl hc)))
    · exact coordPairSep2_of_cube_ge_two a b k1 k2 (Or.inr (Or.inr (Or.inr (Or.inl hc))))
    · exact coordPairSep2_of_cube_ge_two a b k1 k2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
    · exact coordPairSep2_of_cube_ge_two a b k1 k2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
    · fin_cases k1 <;> fin_cases k2 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        tauto
  have hcp := hbox _ _ h
  simp only [boxesSep, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  simp only [coordPairSep2, Bool.or_eq_true, decide_eq_true_eq] at hcp
  rcases hcp with (h0 | h1) | h2
  · refine ⟨0, ?_⟩
    simpa only [boxHi81, boxLo81, snakeCube, snakeFlip] using h0
  · refine ⟨1, ?_⟩
    simpa only [boxHi81, boxLo81, snakeCube, snakeFlip] using h1
  · refine ⟨2, ?_⟩
    simpa only [boxHi81, boxLo81, snakeCube, snakeFlip] using h2

private lemma boxesSep_adj :
    ∀ i : Fin 94, ∀ k1 k2 : Fin 3, ¬ (k1 = 2 ∧ k2 = 0) →
      boxesSep ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ k1 k2 1 = true := by
  decide +kernel

/-! ### Digit-stream parameterization `curvePhi` and real-value map `streamVal` -/

private def natCons (a : Fin 95) (u : ℕ → Fin 95) : ℕ → Fin 95
  | 0 => a
  | k + 1 => u k

@[simp]
private lemma natCons_zero (a : Fin 95) (u : ℕ → Fin 95) : natCons a u 0 = a := rfl

@[simp]
private lemma natCons_succ (a : Fin 95) (u : ℕ → Fin 95) (k : ℕ) :
    natCons a u (k + 1) = u k := rfl

private lemma natCons_self_tail (u : ℕ → Fin 95) :
    natCons (u 0) (fun k ↦ u (k + 1)) = u := by
  ext k; cases k <;> rfl

/-- Cumulative coordinate reflection parity of stream `w` along axis `d` before depth `m`. -/
def curveParity (w : ℕ → Fin 95) (d : Fin 3) : ℕ → Bool
  | 0 => false
  | m + 1 => xor (curveParity w d m) (snakeFlip (w m) d)

/-- Base case for `curveParity`. -/
theorem curveParity_zero (w : ℕ → Fin 95) (d : Fin 3) : curveParity w d 0 = false := by
  simp [curveParity]

/-- Step equation for `curveParity`. -/
theorem curveParity_succ (w : ℕ → Fin 95) (d : Fin 3) (m : ℕ) :
    curveParity w d (m + 1) = xor (curveParity w d m) (snakeFlip (w m) d) := by
  simp [curveParity]

private def curveDigit (w : ℕ → Fin 95) (d : Fin 3) (m : ℕ) : ℝ :=
  if curveParity w d m then (8 - snakeCube (w m) d : ℕ) else snakeCube (w m) d

private lemma curveDigit_nonneg (w : ℕ → Fin 95) (d : Fin 3) (m : ℕ) :
    0 ≤ curveDigit w d m := by
  dsimp only [curveDigit]; split_ifs <;> positivity

private lemma curveDigit_le_eight (w : ℕ → Fin 95) (d : Fin 3) (m : ℕ) :
    curveDigit w d m ≤ 8 := by
  dsimp only [curveDigit]
  have hle := snakeCube_le_eight (w m) d
  split_ifs <;> exact_mod_cast (by omega : _ ≤ 8)

private lemma summable_eight_nine_tail :
    Summable (fun m : ℕ ↦ (8 : ℝ) * (1 / 9 : ℝ) ^ (m + 1)) := by
  have hs : Summable (fun m : ℕ ↦ (1 / 9 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact ((hs.mul_left (1 / 9 : ℝ)).mul_left (8 : ℝ)).congr fun m ↦ by rw [pow_succ']

private lemma summable_94_95_tail : Summable (fun m : ℕ ↦ (94 : ℝ) * (1 / 95 : ℝ) ^ (m + 1)) := by
  have hs : Summable (fun m : ℕ ↦ (1 / 95 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact ((hs.mul_left (1 / 95 : ℝ)).mul_left (94 : ℝ)).congr fun m ↦ by rw [pow_succ']

private lemma summable_curveTerm (w : ℕ → Fin 95) (d : Fin 3) :
    Summable (fun m ↦ curveDigit w d m * (1 / 9 : ℝ) ^ (m + 1)) :=
  Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (curveDigit_nonneg w d m) (by positivity))
    (fun m ↦ mul_le_mul_of_nonneg_right (curveDigit_le_eight w d m) (by positivity))
    summable_eight_nine_tail

/-- Self-similar curve map `curvePhi : (ℕ → Fin 95) → (Fin 3 → ℝ)` into `[0, 1]^3`. -/
def curvePhi (w : ℕ → Fin 95) (d : Fin 3) : ℝ :=
  ∑' m : ℕ, curveDigit w d m * (1 / 9 : ℝ) ^ (m + 1)

/-- Base-`95` real value `streamVal : (ℕ → Fin 95) → ℝ` in `[0, 1]`. -/
def streamVal (w : ℕ → Fin 95) : ℝ :=
  ∑' m : ℕ, (w m : ℝ) * (1 / 95 : ℝ) ^ (m + 1)

private lemma summable_streamVal (w : ℕ → Fin 95) :
    Summable (fun m ↦ (w m : ℝ) * (1 / 95 : ℝ) ^ (m + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (w m).1 ≤ 94 by omega)) (by positivity))
    summable_94_95_tail

private lemma tsum_nine_tail : ∑' m : ℕ, (8 : ℝ) * (1 / 9 : ℝ) ^ (m + 1) = 1 := by
  have hs : HasSum (fun m : ℕ ↦ (1 / 9 : ℝ) ^ m) (1 - (1 / 9 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : HasSum (fun m : ℕ ↦ (1 / 9 : ℝ) ^ (m + 1)) ((1 / 9 : ℝ) * (1 - (1 / 9 : ℝ))⁻¹) := by
    simpa only [pow_succ', mul_comm] using hs.mul_left (1 / 9 : ℝ)
  have h2 := h1.mul_left (8 : ℝ)
  rw [h2.tsum_eq]; norm_num

private lemma tsum_95_tail : ∑' m : ℕ, (94 : ℝ) * (1 / 95 : ℝ) ^ (m + 1) = 1 := by
  have hs : HasSum (fun m : ℕ ↦ (1 / 95 : ℝ) ^ m) (1 - (1 / 95 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : HasSum (fun m : ℕ ↦ (1 / 95 : ℝ) ^ (m + 1)) ((1 / 95 : ℝ) * (1 - (1 / 95 : ℝ))⁻¹) := by
    simpa only [pow_succ', mul_comm] using hs.mul_left (1 / 95 : ℝ)
  have h2 := h1.mul_left (94 : ℝ)
  rw [h2.tsum_eq]; norm_num

theorem curvePhi_nonneg (w : ℕ → Fin 95) (d : Fin 3) : 0 ≤ curvePhi w d :=
  tsum_nonneg fun m ↦ mul_nonneg (curveDigit_nonneg w d m) (by positivity)

theorem curvePhi_le_one (w : ℕ → Fin 95) (d : Fin 3) : curvePhi w d ≤ 1 := by
  have hle := (summable_curveTerm w d).tsum_le_tsum
    (fun m ↦ mul_le_mul_of_nonneg_right (curveDigit_le_eight w d m) (by positivity))
    summable_eight_nine_tail
  exact hle.trans_eq tsum_nine_tail

theorem streamVal_nonneg (w : ℕ → Fin 95) : 0 ≤ streamVal w :=
  tsum_nonneg fun _ ↦ by positivity

theorem streamVal_le_one (w : ℕ → Fin 95) : streamVal w ≤ 1 := by
  have hle := (summable_streamVal w).tsum_le_tsum
    (fun m ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (w m).1 ≤ 94 by omega)) (by positivity))
    summable_94_95_tail
  exact hle.trans_eq tsum_95_tail

private lemma curveParity_cons (a : Fin 95) (u : ℕ → Fin 95) (d : Fin 3) (m : ℕ) :
    curveParity (natCons a u) d (m + 1) = xor (snakeFlip a d) (curveParity u d m) := by
  induction m with
  | zero => simp [curveParity]
  | succ m ih =>
    change xor (curveParity (natCons a u) d (m + 1)) (snakeFlip (natCons a u (m + 1)) d) =
      xor (snakeFlip a d) (xor (curveParity u d m) (snakeFlip (u m) d))
    rw [ih, natCons_succ]
    cases snakeFlip a d <;> cases curveParity u d m <;> cases snakeFlip (u m) d <;> rfl

private lemma curveDigit_cons (a : Fin 95) (u : ℕ → Fin 95) (d : Fin 3) (m : ℕ) :
    curveDigit (natCons a u) d (m + 1) =
      if snakeFlip a d then 8 - curveDigit u d m else curveDigit u d m := by
  dsimp only [curveDigit]
  rw [curveParity_cons, natCons_succ]
  have hle := snakeCube_le_eight (u m) d
  cases snakeFlip a d <;> cases curveParity u d m <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  · rw [Nat.cast_sub hle]; ring
  · rw [Nat.cast_sub hle]; ring

/-- Recursive self-similarity of `curvePhi` on `natCons a u`. -/
private lemma curvePhi_cons (a : Fin 95) (u : ℕ → Fin 95) (d : Fin 3) :
    curvePhi (natCons a u) d =
      ((snakeCube a d : ℝ) +
        if snakeFlip a d then 1 - curvePhi u d else curvePhi u d) / 9 := by
  rw [curvePhi, (summable_curveTerm (natCons a u) d).tsum_eq_zero_add]
  have h0 : curveDigit (natCons a u) d 0 * (1 / 9 : ℝ) ^ (0 + 1) = (snakeCube a d : ℝ) / 9 := by
    simp [curveDigit, curveParity, div_eq_mul_inv]
  rw [h0]
  have htail : (∑' m : ℕ, curveDigit (natCons a u) d (m + 1) * (1 / 9 : ℝ) ^ (m + 1 + 1)) =
      (if snakeFlip a d then 1 - curvePhi u d else curvePhi u d) / 9 := by
    have hmul : ∀ m : ℕ, curveDigit (natCons a u) d (m + 1) * (1 / 9 : ℝ) ^ (m + 1 + 1) =
        (1 / 9 : ℝ) * (curveDigit (natCons a u) d (m + 1) * (1 / 9 : ℝ) ^ (m + 1)) := fun m ↦ by
      rw [pow_succ']; ring
    simp_rw [hmul, tsum_mul_left, curveDigit_cons]
    cases hfl : snakeFlip a d
    · simp only [Bool.false_eq_true, ↓reduceIte, curvePhi]; ring
    · simp only [↓reduceIte]
      have hsub : (∑' m : ℕ, (8 - curveDigit u d m) * (1 / 9 : ℝ) ^ (m + 1)) =
          (∑' m : ℕ, (8 : ℝ) * (1 / 9 : ℝ) ^ (m + 1)) -
            (∑' m : ℕ, curveDigit u d m * (1 / 9 : ℝ) ^ (m + 1)) := by
        simp_rw [sub_mul]
        exact summable_eight_nine_tail.tsum_sub (summable_curveTerm u d)
      rw [hsub, tsum_nine_tail, ← curvePhi]; ring
  rw [htail]; ring

theorem curvePhi_zero (d : Fin 3) : curvePhi (fun _ ↦ 0) d = 0 := by
  simp only [curvePhi, curveDigit, snakeCube_zero, Nat.cast_zero, tsub_zero]
  have hpar : ∀ m, curveParity (fun _ : ℕ ↦ (0 : Fin 95)) d m = false := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => simp [curveParity, ih, snakeFlip_zero]
  simp [hpar]

theorem curvePhi_last (d : Fin 3) : curvePhi (fun _ ↦ ⟨94, by omega⟩) d = 1 := by
  simp only [curvePhi, curveDigit, snakeCube_last]
  have hpar : ∀ m, curveParity (fun _ : ℕ ↦ (⟨94, by omega⟩ : Fin 95)) d m = false := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [curveParity, ih, Bool.false_xor]
      exact snakeFlip_last d
  simp only [hpar, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
  simpa only [mul_comm] using tsum_nine_tail

private lemma streamVal_cons (a : Fin 95) (u : ℕ → Fin 95) :
    streamVal (natCons a u) = ((a : ℝ) + streamVal u) / 95 := by
  rw [streamVal, (summable_streamVal (natCons a u)).tsum_eq_zero_add]
  have h0 : ((natCons a u 0 : Fin 95) : ℝ) * (1 / 95 : ℝ) ^ (0 + 1) = (a : ℝ) / 95 := by
    simp [div_eq_mul_inv]
  have htail : (∑' m : ℕ, ((natCons a u (m + 1) : Fin 95) : ℝ) * (1 / 95 : ℝ) ^ (m + 1 + 1)) =
      streamVal u / 95 := by
    have hmul : ∀ m : ℕ, ((natCons a u (m + 1) : Fin 95) : ℝ) * (1 / 95 : ℝ) ^ (m + 1 + 1) =
        (1 / 95 : ℝ) * ((u m : ℝ) * (1 / 95 : ℝ) ^ (m + 1)) := fun m ↦ by
      simp only [natCons_succ, pow_succ']; ring
    simp_rw [hmul, tsum_mul_left]
    change (1 / 95 : ℝ) * streamVal u = streamVal u / 95
    ring
  rw [h0, htail]; ring

theorem streamVal_zero : streamVal (fun _ ↦ 0) = 0 := by simp [streamVal]

theorem streamVal_last : streamVal (fun _ ↦ ⟨94, by omega⟩) = 1 := by
  change ∑' m : ℕ, ((⟨94, by omega⟩ : Fin 95) : ℝ) * (1 / 95 : ℝ) ^ (m + 1) = 1
  simpa only [Fin.val_mk, Nat.cast_ofNat] using tsum_95_tail

private lemma curvePhi_cons_tail (u : ℕ → Fin 95) (d : Fin 3) :
    curvePhi (natCons (u 0) (fun k ↦ u (k + 1))) d = curvePhi u d := by
  rw [natCons_self_tail]

private lemma curvePhi_le_eight_ninths_of_ne_last {u : ℕ → Fin 95} (hu : (u 0).1 ≠ 94)
    (d : Fin 3) : curvePhi u d ≤ 8 / 9 := by
  rw [← curvePhi_cons_tail u d, curvePhi_cons]
  have h1 : (snakeCube (u 0) d : ℝ) ≤ 7 := by
    exact_mod_cast snakeCube_le_seven_of_ne_last hu d
  have h2 := curvePhi_nonneg (fun k ↦ u (k + 1)) d
  have h3 := curvePhi_le_one (fun k ↦ u (k + 1)) d
  split_ifs <;> linarith

private lemma one_ninth_le_curvePhi_of_ne_zero {u : ℕ → Fin 95} (hu : (u 0).1 ≠ 0)
    (d : Fin 3) : 1 / 9 ≤ curvePhi u d := by
  rw [← curvePhi_cons_tail u d, curvePhi_cons]
  have h1 : (1 : ℝ) ≤ snakeCube (u 0) d := by
    exact_mod_cast one_le_snakeCube_of_ne_zero hu d
  have h2 := curvePhi_nonneg (fun k ↦ u (k + 1)) d
  have h3 := curvePhi_le_one (fun k ↦ u (k + 1)) d
  split_ifs <;> linarith

private def kindOf (i : Fin 95) : Fin 3 :=
  if i.1 = 0 then 0 else if i.1 = 94 then 2 else 1

private lemma curvePhi_mem_box81 (u : ℕ → Fin 95) (d : Fin 3) :
    (boxLo81 (u 0) (kindOf (u 1)) d : ℝ) / 81 ≤ curvePhi u d ∧
      curvePhi u d ≤ (boxHi81 (u 0) (kindOf (u 1)) d : ℝ) / 81 := by
  let v : ℕ → Fin 95 := fun k ↦ u (k + 1)
  have hv_box : (if kindOf (u 1) = 0 then 0 else if kindOf (u 1) = 2 then 8 / 9 else 1 / 9) ≤
      curvePhi v d ∧
      curvePhi v d ≤
      (if kindOf (u 1) = 0 then 1 / 9 else if kindOf (u 1) = 2 then 1 else 8 / 9) := by
    dsimp only [kindOf]
    by_cases h0 : (u 1).1 = 0
    · simp only [h0, ↓reduceIte]
      have hv0 : v 0 = 0 := Fin.ext (by simpa [v] using h0)
      have hhi : curvePhi v d ≤ 1 / 9 := by
        rw [← curvePhi_cons_tail v d, curvePhi_cons, hv0, snakeCube_zero, snakeFlip_zero]
        have := curvePhi_le_one (fun k ↦ v (k + 1)) d
        simp only [Nat.cast_zero, Bool.false_eq_true, ↓reduceIte, zero_add]
        linarith
      exact ⟨curvePhi_nonneg v d, hhi⟩
    · by_cases h94 : (u 1).1 = 94
      · simp only [↓reduceIte, h94]
        have hv94 : v 0 = ⟨94, by omega⟩ := Fin.ext (by simpa [v] using h94)
        have hlo : 8 / 9 ≤ curvePhi v d := by
          rw [← curvePhi_cons_tail v d, curvePhi_cons, hv94, snakeCube_last, snakeFlip_last]
          have := curvePhi_nonneg (fun k ↦ v (k + 1)) d
          simp only [Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte]
          linarith
        exact ⟨hlo, curvePhi_le_one v d⟩
      · simp only [h0, ↓reduceIte, h94]
        exact ⟨one_ninth_le_curvePhi_of_ne_zero (by simpa [v] using h0) d,
          curvePhi_le_eight_ninths_of_ne_last (by simpa [v] using h94) d⟩
  rw [← curvePhi_cons_tail u d, curvePhi_cons]
  change _ ≤ ((snakeCube (u 0) d : ℝ) +
      if snakeFlip (u 0) d then 1 - curvePhi v d else curvePhi v d) / 9 ∧ _
  rcases hv_box with ⟨hlo, hhi⟩
  dsimp only [boxLo81, boxHi81]
  by_cases h0' : (u 1).1 = 0 <;> by_cases h94' : (u 1).1 = 94 <;>
    simp only [kindOf, h0', h94', OfNat.ofNat_ne_zero, Fin.reduceEq, ↓reduceIte] at hlo hhi ⊢ <;>
    (cases snakeFlip (u 0) d <;> simp only [boolNat, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> constructor <;> linarith)

private lemma dist_ge_of_boxesSep {x y : Fin 3 → ℝ} {i j : Fin 95} {k1 k2 : Fin 3} {gap : ℕ}
    (hx : ∀ d, (boxLo81 i k1 d : ℝ) / 81 ≤ x d ∧ x d ≤ (boxHi81 i k1 d : ℝ) / 81)
    (hy : ∀ d, (boxLo81 j k2 d : ℝ) / 81 ≤ y d ∧ y d ≤ (boxHi81 j k2 d : ℝ) / 81)
    (hsep : boxesSep i j k1 k2 gap = true) :
    ∃ d : Fin 3, (gap : ℝ) / 81 ≤ |x d - y d| := by
  simp only [boxesSep, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
    decide_eq_true_eq] at hsep
  obtain ⟨d, hd | hd⟩ := hsep
  · refine ⟨d, ?_⟩
    have hxd := (hx d).2; have hyd := (hy d).1
    have hcast : (boxHi81 i k1 d : ℝ) + (gap : ℝ) ≤ (boxLo81 j k2 d : ℝ) := by exact_mod_cast hd
    rw [abs_of_nonpos (by linarith), neg_sub]; linarith
  · refine ⟨d, ?_⟩
    have hxd := (hx d).1; have hyd := (hy d).2
    have hcast : (boxHi81 j k2 d : ℝ) + (gap : ℝ) ≤ (boxLo81 i k1 d : ℝ) := by exact_mod_cast hd
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma curvePhi_sub_ge_two_of_ge_two {u v : ℕ → Fin 95} (huv : (u 0).1 + 2 ≤ (v 0).1) :
    ∃ d : Fin 3, (2 : ℝ) / 81 ≤ |curvePhi u d - curvePhi v d| :=
  dist_ge_of_boxesSep (curvePhi_mem_box81 u) (curvePhi_mem_box81 v)
    (boxesSep_ge_two (u 0) (v 0) huv (kindOf (u 1)) (kindOf (v 1)))

private lemma curvePhi_sub_ge_one_of_adj {u v : ℕ → Fin 95} (huv : (u 0).1 + 1 = (v 0).1)
    (hk : (u 1).1 ≠ 94 ∨ (v 1).1 ≠ 0) :
    ∃ d : Fin 3, (1 : ℝ) / 81 ≤ |curvePhi u d - curvePhi v d| := by
  have hne : ¬ (kindOf (u 1) = 2 ∧ kindOf (v 1) = 0) := by
    rintro ⟨h1, h2⟩
    rcases hk with h94 | h0
    · simp only [kindOf] at h1
      by_cases ha : (u 1).1 = 0
      · simp [ha] at h1
      · by_cases hb : (u 1).1 = 94
        · exact h94 hb
        · simp [ha, hb] at h1
    · simp only [kindOf] at h2
      by_cases ha : (v 1).1 = 0
      · exact h0 ha
      · by_cases hb : (v 1).1 = 94 <;> simp [ha, hb] at h2
  have hsep := boxesSep_adj ⟨(u 0).1, by omega⟩ (kindOf (u 1)) (kindOf (v 1)) hne
  have hv0 : (⟨(u 0).1 + 1, by omega⟩ : Fin 95) = v 0 := Fin.ext huv
  have hu0 : (⟨(u 0).1, by omega⟩ : Fin 95) = u 0 := Fin.ext rfl
  rw [hu0, hv0] at hsep
  simpa using dist_ge_of_boxesSep (curvePhi_mem_box81 u) (curvePhi_mem_box81 v) hsep

private lemma curvePhi_shift_dist_eq (a : Fin 95) (u v : ℕ → Fin 95) (d : Fin 3) :
    |curvePhi (natCons a u) d - curvePhi (natCons a v) d| =
      |curvePhi u d - curvePhi v d| / 9 := by
  rw [curvePhi_cons, curvePhi_cons]
  cases snakeFlip a d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← sub_div, add_sub_add_left_eq_sub, abs_div,
      show |(9 : ℝ)| = 9 from abs_of_pos (by norm_num)]
  · simp only [↓reduceIte]
    rw [← sub_div, add_sub_add_left_eq_sub,
      show (1 - curvePhi u d) - (1 - curvePhi v d) = -(curvePhi u d - curvePhi v d) by ring,
      abs_div, abs_neg, show |(9 : ℝ)| = 9 from abs_of_pos (by norm_num)]

private lemma curvePhi_drop_dist_eq (w w' : ℕ → Fin 95) (m : ℕ)
    (hpre : ∀ k < m, w k = w' k) (d : Fin 3) :
    |curvePhi w d - curvePhi w' d| =
      |curvePhi (fun k ↦ w (m + k)) d - curvePhi (fun k ↦ w' (m + k)) d| / 9 ^ m := by
  induction m generalizing w w' with
  | zero => simp
  | succ m ih =>
    have h0 : w 0 = w' 0 := hpre 0 (Nat.succ_pos m)
    have hw : curvePhi w d = curvePhi (natCons (w 0) (fun k ↦ w (k + 1))) d :=
      (curvePhi_cons_tail w d).symm
    have hw' : curvePhi w' d = curvePhi (natCons (w' 0) (fun k ↦ w' (k + 1))) d :=
      (curvePhi_cons_tail w' d).symm
    rw [hw, hw', h0, curvePhi_shift_dist_eq]
    have hih := ih (fun k ↦ w (k + 1)) (fun k ↦ w' (k + 1))
      fun k hk ↦ hpre (k + 1) (Nat.succ_lt_succ hk)
    simp only [show ∀ k, m + 1 + k = m + k + 1 by intro k; omega]
    rw [hih, div_div, pow_succ', mul_comm (9 : ℝ)]

private lemma curvePhi_eq_prefix_add_early (w w' : ℕ → Fin 95) (m : ℕ)
    (hpre : ∀ k < m, w k = w' k) (d : Fin 3) :
    |curvePhi w d - curvePhi w' d| ≤ (1 / 9 : ℝ) ^ m := by
  rw [curvePhi_drop_dist_eq w w' m hpre d, div_eq_mul_inv, ← one_div, ← one_div_pow]
  have hle : |curvePhi (fun k ↦ w (m + k)) d - curvePhi (fun k ↦ w' (m + k)) d| ≤ 1 :=
    abs_le.2 ⟨by linarith [curvePhi_nonneg (fun k ↦ w (m + k)) d,
        curvePhi_le_one (fun k ↦ w' (m + k)) d],
      by linarith [curvePhi_le_one (fun k ↦ w (m + k)) d,
        curvePhi_nonneg (fun k ↦ w' (m + k)) d]⟩
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 9) m]

private lemma continuous_curvePhi : Continuous curvePhi := by
  rw [continuous_pi_iff]; intro d
  rw [continuous_iff_continuousAt]; intro w
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 9 : ℝ) < 1)
  have hopen : IsOpen {w' : ℕ → Fin 95 | ∀ k < N, w' k = w k} := by
    rw [show {w' : ℕ → Fin 95 | ∀ k < N, w' k = w k} =
        ⋂ k ∈ Finset.range N, {w' | w' k = w k} by ext w'; simp]
    exact isOpen_biInter_finset fun k _ ↦ by
      rw [show {w' : ℕ → Fin 95 | w' k = w k} =
          (fun p : ℕ → Fin 95 ↦ p k) ⁻¹' ({w k} : Set (Fin 95)) by ext; simp]
      exact (continuous_apply k).isOpen_preimage _ (isOpen_discrete _)
  refine Filter.eventually_of_mem (hopen.mem_nhds fun _ _ ↦ rfl) fun w' hw' ↦ ?_
  rw [Real.dist_eq]
  exact (curvePhi_eq_prefix_add_early _ _ N hw' d).trans_lt hN

/-- Continuity of `curvePhi`. -/
theorem continuous_curvePhi' : Continuous curvePhi := continuous_curvePhi

/-- Compactness of the image `Set.range curvePhi`. -/
theorem isCompact_range_curvePhi : IsCompact (Set.range curvePhi) :=
  isCompact_range continuous_curvePhi

private lemma streamVal_drop_sub (w w' : ℕ → Fin 95) (m : ℕ)
    (hpre : ∀ k < m, w k = w' k) :
    streamVal w - streamVal w' =
      (streamVal (fun k ↦ w (m + k)) - streamVal (fun k ↦ w' (m + k))) / 95 ^ m := by
  induction m generalizing w w' with
  | zero => simp
  | succ m ih =>
    have h0 : w 0 = w' 0 := hpre 0 (Nat.succ_pos m)
    have htail (z : ℕ → Fin 95) :
        streamVal (natCons (z 0) (fun k ↦ z (k + 1))) = streamVal z := by
      rw [natCons_self_tail]
    rw [← htail w, ← htail w', streamVal_cons, streamVal_cons, h0]
    have hih := ih (fun k ↦ w (k + 1)) (fun k ↦ w' (k + 1))
      fun k hk ↦ hpre (k + 1) (Nat.succ_lt_succ hk)
    simp only [show ∀ k, m + 1 + k = m + k + 1 by intro k; omega]
    rw [show (((w' 0 : Fin 95) : ℝ) + streamVal fun k ↦ w (k + 1)) / 95 -
        (((w' 0 : Fin 95) : ℝ) + streamVal fun k ↦ w' (k + 1)) / 95 =
        (streamVal (fun k ↦ w (k + 1)) - streamVal (fun k ↦ w' (k + 1))) / 95 by ring,
      hih, div_div, pow_succ', mul_comm (95 : ℝ)]

private lemma one_sub_curvePhi_repeat_last (u : ℕ → Fin 95) (k : ℕ)
    (hu : ∀ j < k, u j = ⟨94, by omega⟩) (d : Fin 3) :
    1 - curvePhi u d = (1 - curvePhi (fun m ↦ u (k + m)) d) / 9 ^ k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hu0 : u 0 = ⟨94, by omega⟩ := hu 0 (Nat.succ_pos k)
    rw [← curvePhi_cons_tail u d, curvePhi_cons, hu0, snakeCube_last, snakeFlip_last]
    simp only [Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte]
    have hih := ih (fun m ↦ u (m + 1)) fun j hj ↦ hu (j + 1) (Nat.succ_lt_succ hj)
    rw [show 1 - (8 + curvePhi (fun m ↦ u (m + 1)) d) / 9 =
        (1 - curvePhi (fun m ↦ u (m + 1)) d) / 9 by ring]
    have hih' : 1 - curvePhi (fun m ↦ u (m + 1)) d =
        (1 - curvePhi (fun m ↦ u (k + 1 + m)) d) / 9 ^ k := by
      simpa only [show ∀ m, k + m + 1 = k + 1 + m from fun m ↦ by omega] using hih
    rw [hih', div_div, pow_succ', mul_comm (9 : ℝ)]

private lemma curvePhi_repeat_zero (v : ℕ → Fin 95) (k : ℕ)
    (hv : ∀ j < k, v j = 0) (d : Fin 3) :
    curvePhi v d = curvePhi (fun m ↦ v (k + m)) d / 9 ^ k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hv0 : v 0 = 0 := hv 0 (Nat.succ_pos k)
    rw [← curvePhi_cons_tail v d, curvePhi_cons, hv0, snakeCube_zero, snakeFlip_zero]
    simp only [Nat.cast_zero, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hih := ih (fun m ↦ v (m + 1)) fun j hj ↦ hv (j + 1) (Nat.succ_lt_succ hj)
    have hih' : curvePhi (fun m ↦ v (m + 1)) d =
        curvePhi (fun m ↦ v (k + 1 + m)) d / 9 ^ k := by
      simpa only [show ∀ m, k + m + 1 = k + 1 + m from fun m ↦ by omega] using hih
    rw [hih', div_div, pow_succ', mul_comm (9 : ℝ)]

private lemma snake_adj_opposite_sides_k {a : Fin 94} {u v : ℕ → Fin 95} (k : ℕ)
    (hu : ∀ j < k, u j = ⟨94, by omega⟩) (hv : ∀ j < k, v j = 0) :
    ∃ d : Fin 3,
      ((u k).1 ≠ 94 → (1 : ℝ) / 81 / 9 ^ k ≤
        |curvePhi (natCons (⟨a.1, by omega⟩ : Fin 95) u) d -
          curvePhi (natCons (⟨a.1 + 1, by omega⟩ : Fin 95) v) d|) ∧
      ((v k).1 ≠ 0 → (1 : ℝ) / 81 / 9 ^ k ≤
        |curvePhi (natCons (⟨a.1, by omega⟩ : Fin 95) u) d -
          curvePhi (natCons (⟨a.1 + 1, by omega⟩ : Fin 95) v) d|) := by
  obtain ⟨d, hd⟩ := snake_adj_ne a
  refine ⟨d, ?_⟩
  have hmatch := snake_corner_match a d
  have hdiff :
      snakeCube ⟨a.1, by omega⟩ d + 1 = snakeCube ⟨a.1 + 1, by omega⟩ d ∨
      snakeCube ⟨a.1 + 1, by omega⟩ d + 1 = snakeCube ⟨a.1, by omega⟩ d := by
    cases h1 : snakeFlip ⟨a.1, by omega⟩ d <;> cases h2 : snakeFlip ⟨a.1 + 1, by omega⟩ d <;>
      simp only [h1, h2, boolNat, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hmatch <;> omega
  have hu_eq := one_sub_curvePhi_repeat_last u k hu d
  have hv_eq := curvePhi_repeat_zero v k hv d
  have h1u : 0 ≤ 1 - curvePhi (fun m ↦ u (k + m)) d :=
    sub_nonneg.2 (curvePhi_le_one _ d)
  have h0v : 0 ≤ curvePhi (fun m ↦ v (k + m)) d := curvePhi_nonneg _ d
  have h9k_pos : (0 : ℝ) < 9 ^ k := by positivity
  have hu_ge0 : 0 ≤ 1 - curvePhi u d := by rw [hu_eq]; positivity
  have hv_ge0 : 0 ≤ curvePhi v d := by rw [hv_eq]; positivity
  rw [curvePhi_cons, curvePhi_cons]
  rcases hdiff with hinc | hdec
  · have hfl1 : snakeFlip ⟨a.1, by omega⟩ d = false := by
      by_cases h1 : snakeFlip ⟨a.1, by omega⟩ d <;>
        by_cases h2 : snakeFlip ⟨a.1 + 1, by omega⟩ d <;>
        simp_all [boolNat]; omega
    have hfl2 : snakeFlip ⟨a.1 + 1, by omega⟩ d = false := by
      by_cases h1 : snakeFlip ⟨a.1, by omega⟩ d <;>
        by_cases h2 : snakeFlip ⟨a.1 + 1, by omega⟩ d <;>
        simp_all [boolNat]
    simp only [hfl1, hfl2, Bool.false_eq_true, ↓reduceIte]
    have hca : (snakeCube ⟨a.1 + 1, by omega⟩ d : ℝ) = snakeCube ⟨a.1, by omega⟩ d + 1 := by
      exact_mod_cast hinc.symm
    have heq_sub : ((snakeCube ⟨a.1, by omega⟩ d : ℝ) + curvePhi u d) / 9 -
        ((snakeCube ⟨a.1 + 1, by omega⟩ d : ℝ) + curvePhi v d) / 9 =
        -((1 - curvePhi u d) + curvePhi v d) / 9 := by rw [hca]; ring
    rw [heq_sub, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by norm_num)]
    constructor
    · intro huk
      have hle : curvePhi (fun m ↦ u (k + m)) d ≤ 8 / 9 :=
        curvePhi_le_eight_ninths_of_ne_last (by simpa using huk) d
      have hge1 : (1 : ℝ) / 9 / 9 ^ k ≤ 1 - curvePhi u d := by
        rw [hu_eq]; exact div_le_div_of_nonneg_right (by linarith) h9k_pos.le
      calc (1 : ℝ) / 81 / 9 ^ k = ((1 : ℝ) / 9 / 9 ^ k) / 9 := by ring
        _ ≤ ((1 - curvePhi u d) + curvePhi v d) / 9 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
    · intro hvk
      have hge : 1 / 9 ≤ curvePhi (fun m ↦ v (k + m)) d :=
        one_ninth_le_curvePhi_of_ne_zero (by simpa using hvk) d
      have hge1 : (1 : ℝ) / 9 / 9 ^ k ≤ curvePhi v d := by
        rw [hv_eq]; exact div_le_div_of_nonneg_right hge h9k_pos.le
      calc (1 : ℝ) / 81 / 9 ^ k = ((1 : ℝ) / 9 / 9 ^ k) / 9 := by ring
        _ ≤ ((1 - curvePhi u d) + curvePhi v d) / 9 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
  · have hfl1 : snakeFlip ⟨a.1, by omega⟩ d = true := by
      by_cases h1 : snakeFlip ⟨a.1, by omega⟩ d <;>
        by_cases h2 : snakeFlip ⟨a.1 + 1, by omega⟩ d <;>
        simp_all [boolNat]; omega
    have hfl2 : snakeFlip ⟨a.1 + 1, by omega⟩ d = true := by
      by_cases h1 : snakeFlip ⟨a.1, by omega⟩ d <;>
        by_cases h2 : snakeFlip ⟨a.1 + 1, by omega⟩ d <;>
        simp_all [boolNat]
    simp only [hfl1, hfl2, ↓reduceIte]
    have hca : (snakeCube ⟨a.1, by omega⟩ d : ℝ) = snakeCube ⟨a.1 + 1, by omega⟩ d + 1 := by
      exact_mod_cast hdec.symm
    have heq_sub : ((snakeCube ⟨a.1, by omega⟩ d : ℝ) + (1 - curvePhi u d)) / 9 -
        ((snakeCube ⟨a.1 + 1, by omega⟩ d : ℝ) + (1 - curvePhi v d)) / 9 =
        ((1 - curvePhi u d) + curvePhi v d) / 9 := by rw [hca]; ring
    rw [heq_sub, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by norm_num)]
    constructor
    · intro huk
      have hle : curvePhi (fun m ↦ u (k + m)) d ≤ 8 / 9 :=
        curvePhi_le_eight_ninths_of_ne_last (by simpa using huk) d
      have hge1 : (1 : ℝ) / 9 / 9 ^ k ≤ 1 - curvePhi u d := by
        rw [hu_eq]; exact div_le_div_of_nonneg_right (by linarith) h9k_pos.le
      calc (1 : ℝ) / 81 / 9 ^ k = ((1 : ℝ) / 9 / 9 ^ k) / 9 := by ring
        _ ≤ ((1 - curvePhi u d) + curvePhi v d) / 9 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
    · intro hvk
      have hge : 1 / 9 ≤ curvePhi (fun m ↦ v (k + m)) d :=
        one_ninth_le_curvePhi_of_ne_zero (by simpa using hvk) d
      have hge1 : (1 : ℝ) / 9 / 9 ^ k ≤ curvePhi v d := by
        rw [hv_eq]; exact div_le_div_of_nonneg_right hge h9k_pos.le
      calc (1 : ℝ) / 81 / 9 ^ k = ((1 : ℝ) / 9 / 9 ^ k) / 9 := by ring
        _ ≤ ((1 - curvePhi u d) + curvePhi v d) / 9 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)

private lemma one_sub_streamVal_repeat_last (u : ℕ → Fin 95) (k : ℕ)
    (hu : ∀ j < k, u j = ⟨94, by omega⟩) :
    1 - streamVal u = (1 - streamVal (fun m ↦ u (k + m))) / 95 ^ k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hu0 : u 0 = ⟨94, by omega⟩ := hu 0 (Nat.succ_pos k)
    have htail : streamVal (natCons (u 0) (fun m ↦ u (m + 1))) = streamVal u := by
      rw [natCons_self_tail]
    rw [← htail, streamVal_cons, hu0]
    simp only [Nat.cast_ofNat]
    have hih := ih (fun m ↦ u (m + 1)) fun j hj ↦ hu (j + 1) (Nat.succ_lt_succ hj)
    have hih' : 1 - streamVal (fun m ↦ u (m + 1)) =
        (1 - streamVal (fun m ↦ u (k + 1 + m))) / 95 ^ k := by
      simpa only [show ∀ m, k + m + 1 = k + 1 + m from fun m ↦ by omega] using hih
    rw [show 1 - ((94 : ℝ) + streamVal fun m ↦ u (m + 1)) / 95 =
        (1 - streamVal (fun m ↦ u (m + 1))) / 95 by ring,
      hih', div_div, pow_succ', mul_comm (95 : ℝ)]

private lemma streamVal_repeat_zero (v : ℕ → Fin 95) (k : ℕ) (hv : ∀ j < k, v j = 0) :
    streamVal v = streamVal (fun m ↦ v (k + m)) / 95 ^ k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hv0 : v 0 = 0 := hv 0 (Nat.succ_pos k)
    have htail : streamVal (natCons (v 0) (fun m ↦ v (m + 1))) = streamVal v := by
      rw [natCons_self_tail]
    rw [← htail, streamVal_cons, hv0]
    have hih := ih (fun m ↦ v (m + 1)) fun j hj ↦ hv (j + 1) (Nat.succ_lt_succ hj)
    have hih' : streamVal (fun m ↦ v (m + 1)) =
        streamVal (fun m ↦ v (k + 1 + m)) / 95 ^ k := by
      simpa only [show ∀ m, k + m + 1 = k + 1 + m from fun m ↦ by omega] using hih
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    rw [hih', div_div, pow_succ', mul_comm (95 : ℝ)]

private lemma abs_streamVal_sub_le_sq_curvePhi_ordered {w w' : ℕ → Fin 95}
    (hne : ∃ m, w m ≠ w' m) (hlt : ∀ m, (∀ k < m, w k = w' k) → w m ≠ w' m → w m < w' m) :
    |streamVal w - streamVal w'| ≤ 6561 * ∑ d : Fin 3, (curvePhi w d - curvePhi w' d) ^ 2 := by
  classical
  let m := Nat.find hne
  have hm_ne : w m ≠ w' m := Nat.find_spec hne
  have hm_pre : ∀ k < m, w k = w' k := fun k hk ↦ not_not.1 (Nat.find_min hne hk)
  have hm_lt : (w m).1 < (w' m).1 := hlt m hm_pre hm_ne
  let u : ℕ → Fin 95 := fun j ↦ w (m + j)
  let v : ℕ → Fin 95 := fun j ↦ w' (m + j)
  have hval_drop := streamVal_drop_sub w w' m hm_pre
  have hphi_drop (d : Fin 3) := curvePhi_drop_dist_eq w w' m hm_pre d
  have h81_le_95 : (81 : ℝ) ^ m ≤ 95 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hpow9 : (81 : ℝ) ^ m = (9 ^ m) ^ 2 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have h95pos : (0 : ℝ) < 95 ^ m := by positivity
  by_cases hgap2 : (u 0).1 + 2 ≤ (v 0).1
  · obtain ⟨d, hd⟩ := curvePhi_sub_ge_two_of_ge_two hgap2
    have hphi_d : (2 : ℝ) / 81 / 9 ^ m ≤ |curvePhi w d - curvePhi w' d| := by
      rw [hphi_drop d]; exact div_le_div_of_nonneg_right hd (by positivity)
    have hval_bd : |streamVal w - streamVal w'| ≤ 1 / 95 ^ m := by
      have hu0 := streamVal_nonneg (fun k ↦ w (m + k))
      have hu1 := streamVal_le_one (fun k ↦ w (m + k))
      have hv0 := streamVal_nonneg (fun k ↦ w' (m + k))
      have hv1 := streamVal_le_one (fun k ↦ w' (m + k))
      rw [hval_drop, abs_div, abs_of_pos h95pos]
      exact div_le_div_of_nonneg_right
        (abs_le.2 ⟨by linarith, by linarith⟩) h95pos.le
    have h95 : (1 : ℝ) / 95 ^ m ≤ 1 / (9 ^ m) ^ 2 := by
      rw [← hpow9]; exact one_div_le_one_div_of_le (by positivity) h81_le_95
    have hsq : ((2 : ℝ) / 81 / 9 ^ m) ^ 2 ≤ (curvePhi w d - curvePhi w' d) ^ 2 := by
      rw [← sq_abs (curvePhi w d - curvePhi w' d)]
      exact pow_le_pow_left₀ (by positivity) hphi_d 2
    have hsum : (curvePhi w d - curvePhi w' d) ^ 2 ≤
        ∑ d' : Fin 3, (curvePhi w d' - curvePhi w' d') ^ 2 :=
      Finset.single_le_sum (fun d' _ ↦ sq_nonneg (curvePhi w d' - curvePhi w' d'))
        (Finset.mem_univ d)
    have h1 : (1 : ℝ) / (9 ^ m) ^ 2 ≤ 6561 * ((2 : ℝ) / 81 / 9 ^ m) ^ 2 := by
      rw [show (6561 : ℝ) * ((2 : ℝ) / 81 / 9 ^ m) ^ 2 = 4 / (9 ^ m) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (hsq.trans hsum) (by norm_num : (0 : ℝ) ≤ 6561)]
  · have hu0_lt : (u 0).1 < (v 0).1 := hm_lt
    have hadj : (u 0).1 + 1 = (v 0).1 := by omega
    let P : ℕ → Prop := fun j ↦ u (j + 1) ≠ ⟨94, by omega⟩ ∨ v (j + 1) ≠ 0
    by_cases hex : ∃ j, P j
    · let k := Nat.find hex
      have hk_spec : u (k + 1) ≠ ⟨94, by omega⟩ ∨ v (k + 1) ≠ 0 := Nat.find_spec hex
      have hk_pre_u : ∀ j < k, u (j + 1) = ⟨94, by omega⟩ := fun j hj ↦
        not_not.1 fun hne' ↦ Nat.find_min hex hj (Or.inl hne')
      have hk_pre_v : ∀ j < k, v (j + 1) = 0 := fun j hj ↦
        not_not.1 fun hne' ↦ Nat.find_min hex hj (Or.inr hne')
      let a : Fin 94 := ⟨(u 0).1, by omega⟩
      let u' : ℕ → Fin 95 := fun j ↦ u (j + 1)
      let v' : ℕ → Fin 95 := fun j ↦ v (j + 1)
      have hu_eq : u = natCons (⟨a.1, by omega⟩ : Fin 95) u' := by
        funext j; cases j <;> rfl
      have hv0 : v 0 = ⟨a.1 + 1, by omega⟩ := Fin.ext hadj.symm
      have hv_eq : v = natCons (⟨a.1 + 1, by omega⟩ : Fin 95) v' := by
        funext j; cases j with
        | zero => exact hv0
        | succ j => rfl
      obtain ⟨d, hd1, hd2⟩ := snake_adj_opposite_sides_k (a := a) (u := u') (v := v') k
        hk_pre_u hk_pre_v
      have hphi_d : (1 : ℝ) / 81 / 9 ^ (m + k) ≤ |curvePhi w d - curvePhi w' d| := by
        have hstep : (1 : ℝ) / 81 / 9 ^ k ≤ |curvePhi u d - curvePhi v d| := by
          rw [hu_eq, hv_eq]
          rcases hk_spec with hu94 | hv0'
          · exact hd1 fun he ↦ hu94 (Fin.ext he)
          · exact hd2 fun he ↦ hv0' (Fin.ext he)
        have hdrop_d : |curvePhi w d - curvePhi w' d| = |curvePhi u d - curvePhi v d| / 9 ^ m :=
          hphi_drop d
        rw [hdrop_d, add_comm m k, pow_add, ← div_div]
        exact div_le_div_of_nonneg_right hstep (pow_pos (by norm_num : (0 : ℝ) < 9) m).le
      have hval_tail : |streamVal u - streamVal v| ≤ 1 / 95 ^ k := by
        have h1 : streamVal u = ((a.1 : ℝ) + streamVal u') / 95 := by
          rw [hu_eq, streamVal_cons]
        have h2 : streamVal v = ((a.1 + 1 : ℝ) + streamVal v') / 95 := by
          rw [hv_eq, streamVal_cons]; simp [a]
        have h1u := one_sub_streamVal_repeat_last u' k hk_pre_u
        have h0v := streamVal_repeat_zero v' k hk_pre_v
        have hsub : streamVal v - streamVal u =
            ((1 - streamVal u') + streamVal v') / 95 := by rw [h1, h2]; ring
        have hnum : (1 - streamVal u') + streamVal v' =
            ((1 - streamVal (fun n ↦ u' (k + n))) +
              streamVal (fun n ↦ v' (k + n))) / 95 ^ k := by rw [h1u, h0v, add_div]
        have hnonneg : 0 ≤ streamVal v - streamVal u := by
          rw [hsub, hnum]
          have := streamVal_le_one (fun n ↦ u' (k + n))
          have := streamVal_nonneg (fun n ↦ v' (k + n))
          positivity
        have hle2 : streamVal v - streamVal u ≤ 2 / 95 ^ (k + 1) := by
          rw [hsub, hnum, div_div, pow_succ', mul_comm (95 : ℝ)]
          have := streamVal_nonneg (fun n ↦ u' (k + n))
          have := streamVal_le_one (fun n ↦ v' (k + n))
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [abs_sub_comm, abs_of_nonneg hnonneg]
        calc streamVal v - streamVal u ≤ 2 / 95 ^ (k + 1) := hle2
          _ ≤ 1 / 95 ^ k := by
              rw [pow_succ']
              exact (div_le_div_iff₀ (by positivity) (by positivity)).2
                (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 95) k])
      have hval_full : |streamVal w - streamVal w'| ≤ 1 / 95 ^ (m + k) := by
        have hdrop' : |streamVal w - streamVal w'| = |streamVal u - streamVal v| / 95 ^ m := by
          rw [hval_drop, abs_div, abs_of_pos h95pos]
        rw [hdrop']
        calc |streamVal u - streamVal v| / 95 ^ m
            ≤ (1 / 95 ^ k) / 95 ^ m := div_le_div_of_nonneg_right hval_tail h95pos.le
          _ = 1 / 95 ^ (m + k) := by rw [div_div, pow_add, mul_comm]
      have h81mk : (81 : ℝ) ^ (m + k) ≤ 95 ^ (m + k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (m + k)
      have hpow9mk : (81 : ℝ) ^ (m + k) = (9 ^ (m + k)) ^ 2 := by
        rw [show (81 : ℝ) = 9 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      have h95mk : (1 : ℝ) / 95 ^ (m + k) ≤ 1 / (9 ^ (m + k)) ^ 2 := by
        rw [← hpow9mk]; exact one_div_le_one_div_of_le (by positivity) h81mk
      have hsq : ((1 : ℝ) / 81 / 9 ^ (m + k)) ^ 2 ≤ (curvePhi w d - curvePhi w' d) ^ 2 := by
        rw [← sq_abs (curvePhi w d - curvePhi w' d)]
        exact pow_le_pow_left₀ (by positivity) hphi_d 2
      have hsum : (curvePhi w d - curvePhi w' d) ^ 2 ≤
          ∑ d' : Fin 3, (curvePhi w d' - curvePhi w' d') ^ 2 :=
        Finset.single_le_sum (fun d' _ ↦ sq_nonneg (curvePhi w d' - curvePhi w' d'))
          (Finset.mem_univ d)
      have h1 : (1 : ℝ) / (9 ^ (m + k)) ^ 2 ≤
          6561 * ((1 : ℝ) / 81 / 9 ^ (m + k)) ^ 2 := by
        rw [show (6561 : ℝ) * ((1 : ℝ) / 81 / 9 ^ (m + k)) ^ 2 = 1 / (9 ^ (m + k)) ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_left (hsq.trans hsum) (by norm_num : (0 : ℝ) ≤ 6561)]
    · simp only [P, not_exists, not_or, not_ne_iff] at hex
      have hu_tail : (fun j ↦ u (j + 1)) = fun _ ↦ ⟨94, by omega⟩ := funext fun j ↦ (hex j).1
      have hv_tail : (fun j ↦ v (j + 1)) = fun _ ↦ 0 := funext fun j ↦ (hex j).2
      have hval_eq : streamVal u = streamVal v := by
        have h1 : streamVal u = streamVal (natCons (u 0) (fun j ↦ u (j + 1))) :=
          (congrArg streamVal (natCons_self_tail u)).symm
        have h2 : streamVal v = streamVal (natCons (v 0) (fun j ↦ v (j + 1))) :=
          (congrArg streamVal (natCons_self_tail v)).symm
        rw [h1, h2, streamVal_cons, streamVal_cons, hu_tail, hv_tail, streamVal_last,
          streamVal_zero, ← hadj]
        push_cast; ring
      have hval0 : |streamVal w - streamVal w'| = 0 := by
        have hdrop' : streamVal w - streamVal w' = (streamVal u - streamVal v) / 95 ^ m := hval_drop
        rw [hdrop', hval_eq, sub_self, zero_div, abs_zero]
      rw [hval0]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Quadratic Whitney bound on `curvePhi` and `streamVal`:
`|streamVal w - streamVal w'| ≤ 6561 * ∑ d : Fin 3, (curvePhi w d - curvePhi w' d) ^ 2`. -/
theorem abs_streamVal_sub_le_sq_curvePhi (w w' : ℕ → Fin 95) :
    |streamVal w - streamVal w'| ≤ 6561 * ∑ d : Fin 3, (curvePhi w d - curvePhi w' d) ^ 2 := by
  classical
  by_cases heq : w = w'
  · subst heq; simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, le_rfl]
  · have hne : ∃ m, w m ≠ w' m := Function.ne_iff.1 heq
    let m := Nat.find hne
    have hm_ne : w m ≠ w' m := Nat.find_spec hne
    have hm_pre : ∀ k < m, w k = w' k := fun k hk ↦ not_not.1 (Nat.find_min hne hk)
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · refine abs_streamVal_sub_le_sq_curvePhi_ordered hne fun k hk1 hk2 ↦ ?_
      have hkm : k = m := by
        by_contra hne_km
        rcases lt_or_gt_of_ne hne_km with h1 | h2
        · exact hk2 (hm_pre k h1)
        · exact hm_ne (hk1 m h2)
      subst hkm; exact hlt
    · rw [abs_sub_comm]
      have heq_sum : ∑ d : Fin 3, (curvePhi w d - curvePhi w' d) ^ 2 =
          ∑ d : Fin 3, (curvePhi w' d - curvePhi w d) ^ 2 :=
        Finset.sum_congr rfl fun d _ ↦ by ring
      rw [heq_sum]
      refine abs_streamVal_sub_le_sq_curvePhi_ordered ⟨m, hm_ne.symm⟩ fun k hk1 hk2 ↦ ?_
      have hkm : k = m := by
        by_contra hne_km
        rcases lt_or_gt_of_ne hne_km with h1 | h2
        · exact hk2 (hm_pre k h1).symm
        · exact hm_ne.symm (hk1 m h2)
      subst hkm; exact hgt

/-- Two digit streams mapping to the same point in `[0, 1]^3` have identical `streamVal`. -/
theorem streamVal_eq_of_curvePhi_eq {w w' : ℕ → Fin 95} (h : curvePhi w = curvePhi w') :
    streamVal w = streamVal w' := by
  have hle := abs_streamVal_sub_le_sq_curvePhi w w'
  simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

/-! ### Discrete level-`m` grid stream from `(0, 0, 0)` to `(1, 1, 1)` -/

/-- Level-`m` base-`95` stream for index `j : ℕ`, padding digits beyond depth `m` with `0`
(for `j < 95 ^ m`, stepping `j → j + 1` stays within `1 / 9 ^ m` in every coordinate; for
`j = 95 ^ m`, all digits are `94`, hitting `(1, 1, 1)`). -/
@[expose]
def gridStream (m j : ℕ) (k : ℕ) : Fin 95 :=
  if j ≥ 95 ^ m then ⟨94, by omega⟩
  else if k < m then ⟨(j / 95 ^ (m - 1 - k)) % 95, Nat.mod_lt _ (by omega)⟩
  else 0

/-- Definitional unfolding of `gridStream`. -/
theorem gridStream_def (m j k : ℕ) :
    gridStream m j k =
      if j ≥ 95 ^ m then ⟨94, by omega⟩
      else if k < m then ⟨(j / 95 ^ (m - 1 - k)) % 95, Nat.mod_lt _ (by omega)⟩
      else 0 := rfl

theorem gridStream_zero_eq (m : ℕ) : gridStream m 0 = fun _ ↦ 0 := by
  ext k
  have hpow : ¬ (0 ≥ 95 ^ m) := not_le.2 (by positivity)
  simp [gridStream, hpow]

theorem gridStream_top_eq (m : ℕ) : gridStream m (95 ^ m) = fun _ ↦ ⟨94, by omega⟩ := by
  ext k; simp [gridStream]

private lemma gridStream_prefix_eq_of_eq (m j₁ j₂ : ℕ) (hj₁ : j₁ < 95 ^ m) (hj₂ : j₂ < 95 ^ m)
    (t : ℕ) (ht : t ≤ m) (hdiv : j₁ / 95 ^ (m - t) = j₂ / 95 ^ (m - t)) (k : ℕ) (hk : k < t) :
    gridStream m j₁ k = gridStream m j₂ k := by
  have h1 : ¬ (j₁ ≥ 95 ^ m) := not_le.2 hj₁
  have h2 : ¬ (j₂ ≥ 95 ^ m) := not_le.2 hj₂
  have hkm : k < m := hk.trans_le ht
  simp only [gridStream, h1, h2, hkm, ↓reduceIte, Fin.ext_iff]
  have hexp : m - 1 - k = (m - t) + (t - 1 - k) := by omega
  rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

private lemma curvePhi_eq_prefix_add (w w' : ℕ → Fin 95) (m : ℕ) (hpre : ∀ k < m, w k = w' k)
    (d : Fin 3) :
    |curvePhi w d - curvePhi w' d| ≤ (1 / 9 : ℝ) ^ m :=
  curvePhi_eq_prefix_add_early w w' m hpre d

/-- Consecutive grid points at level `m` have coordinate distance at most `(1 / 9) ^ m`. -/
theorem gridStream_step_le (m j : ℕ) (hj : j < 95 ^ m) (d : Fin 3) :
    |curvePhi (gridStream m (j + 1)) d - curvePhi (gridStream m j) d| ≤ (1 / 9 : ℝ) ^ m := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with htop | hlt
  · rw [show j + 1 = 95 ^ m from htop, gridStream_top_eq]
    have hpre : ∀ k < m, gridStream m j k = ⟨94, by omega⟩ := fun k hk ↦ by
      have h1 : ¬ (j ≥ 95 ^ m) := not_le.2 hj
      have hj_eq : j = 95 ^ m - 1 := by omega
      have hval : (gridStream m j k).1 = (j / 95 ^ (m - 1 - k)) % 95 := by
        simp [gridStream, h1, hk]
      have hdiv : (95 ^ m - 1) / 95 ^ (m - 1 - k) = 95 ^ (k + 1) - 1 := by
        have hm1 : 95 ^ m = 95 ^ (k + 1) * 95 ^ (m - 1 - k) := by
          rw [← pow_add]; congr 1; omega
        have hpos : 0 < 95 ^ (m - 1 - k) := by positivity
        have h1' : 1 ≤ 95 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have hprod : 1 ≤ 95 ^ (k + 1) * 95 ^ (m - 1 - k) :=
          Nat.succ_le_of_lt (Nat.mul_pos h1' hpos)
        rw [hm1, show 95 ^ (k + 1) * 95 ^ (m - 1 - k) - 1 =
            (95 ^ (m - 1 - k) - 1) + (95 ^ (k + 1) - 1) * 95 ^ (m - 1 - k) by
          zify [hprod, h1', hpos]; ring]
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [Fin.ext_iff, hval, hj_eq, hdiv]
      have hk1 : 95 ^ (k + 1) = 95 ^ k * 95 := by rw [pow_succ]
      rw [hk1, show 95 ^ k * 95 - 1 = (95 ^ k - 1) * 95 + 94 by
        have h1' : 1 ≤ 95 ^ k := Nat.one_le_pow _ _ (by omega)
        have hprod : 1 ≤ 95 ^ k * 95 := Nat.succ_le_of_lt (Nat.mul_pos h1' (by omega))
        zify [hprod, h1']; ring]
      rw [add_comm _ 94, Nat.add_mul_mod_self_right]
    exact curvePhi_eq_prefix_add _ _ m (fun k hk ↦ (hpre k hk).symm) d
  · have hdiv0 : j / 95 ^ m = (j + 1) / 95 ^ m := by
      rw [Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hlt]
    let S := (Finset.range (m + 1)).filter fun t ↦ j / 95 ^ (m - t) = (j + 1) / 95 ^ (m - t)
    have h0S : 0 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos m), by simpa using hdiv0⟩
    let t := S.max' ⟨0, h0S⟩
    have ht_mem := S.max'_mem ⟨0, h0S⟩
    have ht_le : t ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 ht_mem).1)
    have ht_div : j / 95 ^ (m - t) = (j + 1) / 95 ^ (m - t) := (Finset.mem_filter.1 ht_mem).2
    have htm_lt : t < m := by
      rcases eq_or_lt_of_le ht_le with h_eq | hlt_t
      · rw [h_eq] at ht_div; simp at ht_div
      · exact hlt_t
    have ht1_not : j / 95 ^ (m - (t + 1)) ≠ (j + 1) / 95 ^ (m - (t + 1)) := fun h ↦ by
      have hmem : t + 1 ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_lt_succ htm_lt), h⟩
      linarith [Finset.le_max' S (t + 1) hmem]
    have hpow_rel : 95 ^ (m - t) = 95 * 95 ^ (m - (t + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hq_rel : ∀ n : ℕ, n / 95 ^ (m - (t + 1)) =
        (n / 95 ^ (m - t)) * 95 + (n / 95 ^ (m - (t + 1))) % 95 := fun n ↦ by
      rw [hpow_rel, mul_comm 95, ← Nat.div_div_eq_div_mul, mul_comm _ 95]
      exact (Nat.div_add_mod (n / 95 ^ (m - (t + 1))) 95).symm
    have hdigit_succ :
        (j / 95 ^ (m - (t + 1))) % 95 + 1 = ((j + 1) / 95 ^ (m - (t + 1))) % 95 ∧
        (j + 1) % 95 ^ (m - (t + 1)) = 0 := by
      have hmod_le : (j / 95 ^ (m - (t + 1))) % 95 < 95 := Nat.mod_lt _ (by omega)
      have hmod2_le : ((j + 1) / 95 ^ (m - (t + 1))) % 95 < 95 := Nat.mod_lt _ (by omega)
      have hstep_div :
          (j + 1) / 95 ^ (m - (t + 1)) = j / 95 ^ (m - (t + 1)) ∨
          (j + 1) / 95 ^ (m - (t + 1)) = j / 95 ^ (m - (t + 1)) + 1 ∧
            (j + 1) % 95 ^ (m - (t + 1)) = 0 := by
        have hpos : 0 < 95 ^ (m - (t + 1)) := by positivity
        have hdm := Nat.div_add_mod j (95 ^ (m - (t + 1)))
        by_cases hwrap : j % 95 ^ (m - (t + 1)) + 1 < 95 ^ (m - (t + 1))
        · left
          rw [show j + 1 = 95 ^ (m - (t + 1)) * (j / 95 ^ (m - (t + 1))) +
              (j % 95 ^ (m - (t + 1)) + 1) by omega,
            Nat.mul_add_div hpos, Nat.div_eq_of_lt hwrap, add_zero]
        · right
          have heq : j % 95 ^ (m - (t + 1)) + 1 = 95 ^ (m - (t + 1)) := by
            have := Nat.mod_lt j hpos; omega
          have hj1 : j + 1 = (j / 95 ^ (m - (t + 1)) + 1) * 95 ^ (m - (t + 1)) := by
            nlinarith
          rw [hj1, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left]
          exact ⟨rfl, rfl⟩
      rcases hstep_div with heq_d | ⟨hinc_d, hmod0⟩
      · exact absurd heq_d.symm ht1_not
      · have hq1 := hq_rel j
        have hq2 := hq_rel (j + 1)
        rw [ht_div] at hq1
        omega
    have hpre_t : ∀ k < t, gridStream m (j + 1) k = gridStream m j k := fun k hk ↦
      gridStream_prefix_eq_of_eq m (j + 1) j hlt hj t ht_le ht_div.symm k hk
    rw [curvePhi_drop_dist_eq _ _ t hpre_t d]
    let u := fun k ↦ gridStream m j (t + k)
    let v := fun k ↦ gridStream m (j + 1) (t + k)
    have hu0 : (u 0).1 + 1 = (v 0).1 := by
      dsimp only [u, v]
      have h1 : ¬ (j ≥ 95 ^ m) := not_le.2 hj
      have h2 : ¬ (j + 1 ≥ 95 ^ m) := not_le.2 hlt
      simp only [gridStream, h1, h2, htm_lt, Nat.add_zero, ↓reduceIte,
        show m - 1 - t = m - (t + 1) by omega]
      exact hdigit_succ.1
    have hv_tail : ∀ k ≥ 1, v k = 0 := fun k hk ↦ by
      dsimp only [v]
      have h2 : ¬ (j + 1 ≥ 95 ^ m) := not_le.2 hlt
      by_cases hkm : t + k < m
      · simp only [gridStream, h2, hkm, ↓reduceIte, Fin.ext_iff, Fin.val_zero]
        have hdvd' : 95 * 95 ^ (m - 1 - (t + k)) ∣ j + 1 := by
          have hdiv0' := Nat.dvd_of_mod_eq_zero hdigit_succ.2
          have hexp : m - (t + 1) = k + (m - 1 - (t + k)) := by omega
          rw [hexp, pow_add] at hdiv0'
          exact (mul_dvd_mul_right (dvd_pow_self 95 (by omega)) _).trans hdiv0'
        obtain ⟨q, hq⟩ := hdvd'
        rw [hq, show (95 * 95 ^ (m - 1 - (t + k))) * q = (q * 95) * 95 ^ (m - 1 - (t + k)) by ring,
          Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]
      · simp [gridStream, h2, hkm]
    have hu_tail : ∀ k, 1 ≤ k → t + k < m → u k = ⟨94, by omega⟩ := fun k hk hkm ↦ by
      dsimp only [u]
      have h1 : ¬ (j ≥ 95 ^ m) := not_le.2 hj
      simp only [gridStream, h1, hkm, ↓reduceIte, Fin.ext_iff]
      have hdiv0' := Nat.dvd_of_mod_eq_zero hdigit_succ.2
      obtain ⟨q, hq⟩ := hdiv0'
      have hj_eq : j = (95 ^ (m - 1 - (t + k)) - 1) +
          (q * 95 ^ k - 1) * 95 ^ (m - 1 - (t + k)) := by
        have hqpos : 0 < q := by
          by_contra hq0
          have hqz : q = 0 := by omega
          rw [hqz, mul_zero] at hq; omega
        have hexp : m - (t + 1) = k + (m - 1 - (t + k)) := by omega
        have hpos1 : 1 ≤ q * 95 ^ k := Nat.succ_le_of_lt (Nat.mul_pos hqpos (pow_pos (by omega) _))
        have hpos2 : 1 ≤ 95 ^ (m - 1 - (t + k)) := Nat.one_le_pow _ _ (by omega)
        have hprod : 1 ≤ (q * 95 ^ k) * 95 ^ (m - 1 - (t + k)) :=
          Nat.succ_le_of_lt (Nat.mul_pos hpos1 hpos2)
        rw [hexp, pow_add] at hq
        zify [hprod, hpos1, hpos2]
        rw [show (j : ℤ) = (j + 1 : ℕ) - 1 by omega, hq]
        push_cast; ring
      have hpos2 : 0 < 95 ^ (m - 1 - (t + k)) := by positivity
      rw [hj_eq, Nat.add_mul_div_right _ _ hpos2, Nat.div_eq_of_lt (by omega), zero_add]
      have hk1 : q * 95 ^ k = (q * 95 ^ (k - 1)) * 95 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have hpos3 : 1 ≤ q * 95 ^ (k - 1) := by
        have hqpos : 0 < q := by
          by_contra hq0
          have hqz : q = 0 := by omega
          rw [hqz, mul_zero] at hq; omega
        exact Nat.succ_le_of_lt (Nat.mul_pos hqpos (pow_pos (by omega) _))
      have hprod3 : 1 ≤ (q * 95 ^ (k - 1)) * 95 :=
        Nat.succ_le_of_lt (Nat.mul_pos hpos3 (by omega))
      rw [hk1, show q * 95 ^ (k - 1) * 95 - 1 = (q * 95 ^ (k - 1) - 1) * 95 + 94 by
        zify [hprod3, hpos3]; ring]
      rw [add_comm _ 94, Nat.add_mul_mod_self_right]
    let a : Fin 94 := ⟨(u 0).1, by omega⟩
    have hv_eq : v = natCons (⟨a.1 + 1, by omega⟩ : Fin 95) (fun _ ↦ 0) := by
      funext k; cases k with
      | zero => exact Fin.ext hu0.symm
      | succ k => exact hv_tail (k + 1) (Nat.succ_pos k)
    let u_exit : ℕ → Fin 95 := natCons (⟨a.1, by omega⟩ : Fin 95) (fun _ ↦ ⟨94, by omega⟩)
    have hmatch : curvePhi v d = curvePhi u_exit d := by
      rw [hv_eq, curvePhi_cons, curvePhi_cons, curvePhi_zero, curvePhi_last]
      have hcr : (snakeCube ⟨a.1, by omega⟩ d : ℝ) +
            (boolNat (!(snakeFlip ⟨a.1, by omega⟩ d)) : ℝ) =
          (snakeCube ⟨a.1 + 1, by omega⟩ d : ℝ) +
            (boolNat (snakeFlip ⟨a.1 + 1, by omega⟩ d) : ℝ) := by
        exact_mod_cast snake_corner_match a d
      cases h1 : snakeFlip ⟨a.1, by omega⟩ d <;> cases h2 : snakeFlip ⟨a.1 + 1, by omega⟩ d <;>
        simp only [h1, h2, boolNat, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hcr <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self, add_zero]; linarith)
    have hu_pre : ∀ k < m - t, u k = u_exit k := fun k hk ↦ by
      cases k with
      | zero => rfl
      | succ k => exact hu_tail (k + 1) (Nat.succ_pos k) (by omega)
    have hdist_u : |curvePhi u d - curvePhi u_exit d| ≤ (1 / 9 : ℝ) ^ (m - t) :=
      curvePhi_eq_prefix_add u u_exit (m - t) hu_pre d
    rw [← hmatch, abs_sub_comm] at hdist_u
    dsimp only [u, v] at hdist_u
    have h9 : (1 / 9 : ℝ) ^ (m - t) / 9 ^ t = (1 / 9 : ℝ) ^ m := by
      rw [div_eq_mul_inv, ← one_div, ← one_div_pow, ← pow_add, Nat.sub_add_cancel ht_le]
    exact (div_le_div_of_nonneg_right hdist_u (by positivity)).trans_eq h9

end Papers.arxiv_2110_14759

end



