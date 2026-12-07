module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14782.MarkedOrderedTrees
public import Papers.arxiv_2106_14782.ThreeMotzkinBijection

import Mathlib.Data.Fintype.Pi

/-!
# Skew Dyck Paths, Contour Bijection, and Six-Way OEIS A002212 Equivalences

Formalization of the skew Dyck path model, Deutsch–Munarini–Rinaldi contour-walk bijection, and
unified six-structure bijection chain from Section 4 ("Marked ordered trees", lines 786–831) and
Section 6 ("Connecting unary-binary trees with multi-edge trees", line 1408) of Helmut Prodinger,
*"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782v2`, text revision August 16, 2021), under standard Lean axioms:
1. Skew Dyck steps `SkewStep` (`up` $(1,1)$, `down` $(1,-1)$, `left` $(-1,-1)$), 2D lattice
   trajectory `skewTrajectory`, and equivalence `nodup_skewTrajectory_iff` /
   `skewDyck_nodup_iff_noULLU` between geometric non-self-intersection `(skewTrajectory w).Nodup`
   and adjacent `UL`/`LU`-avoidance `SkewNoULLU w`.
2. Skew Dyck paths `SkewDyckPath n` of semilength `n` (`2 * n` steps), contour walk
   `MarkedOrderedTree.contourWalk`, explicit reversible bijection `markedTreeEquivSkewDyckPath`,
   cardinality identity `card_skewDyckPath`, and verification of the `10` paths of semilength `3`
   (`card_skewDyckPath_three`) depicted in Section 4.
3. Explicit size-indexed bijections linking all six OEIS A002212 combinatorial families studied in
   the paper (`UnaryBinaryTree (Fin 1)`, `HexTree`, `MarkedOrderedTree`, `SkewDyckPath`,
   `MultiEdgeTree`, and `ColoredMotzkinPath 3`).

## Main declarations

* `Papers.arxiv_2106_14782.SkewStep`,
  `Papers.arxiv_2106_14782.skewTrajectory`,
  `Papers.arxiv_2106_14782.nodup_skewTrajectory_iff`,
  `Papers.arxiv_2106_14782.skewDyck_nodup_iff_noULLU`,
  `Papers.arxiv_2106_14782.IsSkewDyckWord`,
  `Papers.arxiv_2106_14782.SkewDyckPath`.
* `Papers.arxiv_2106_14782.MarkedOrderedTree.contourWalk`,
  `Papers.arxiv_2106_14782.markedTreeEquivSkewDyckPath`,
  `Papers.arxiv_2106_14782.card_skewDyckPath`,
  `Papers.arxiv_2106_14782.card_skewDyckPath_three`.
* `Papers.arxiv_2106_14782.hexTreeEquivMarkedTree`,
  `Papers.arxiv_2106_14782.skewDyckPathEquivThreeMotzkin`,
  `Papers.arxiv_2106_14782.oeisA002212_six_counts_eq`.

## Source correspondence

Anchored to `main.tex`:
* Skew Dyck paths, contour-walk bijection, and 10 diagrams of semilength 3 (Section 4,
  lines 786–831): `SkewDyckPath`, `skewDyck_nodup_iff_noULLU`, `markedTreeEquivSkewDyckPath`,
  `card_skewDyckPath_three`.
* Bijective linkage of all structures studied in the paper (Section 1, lines 101–102 & Section 6,
  line 1408): `hexTreeEquivMarkedTree`, `skewDyckPathEquivThreeMotzkin`,
  `oeisA002212_six_counts_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14782

open Finset

/-! ### Skew Dyck paths and non-self-intersection characterization -/

/-- Elementary steps of a skew Dyck path: `up` $(1, 1)$, `down` $(1, -1)$, and `left`
$(-1, -1)$. -/
inductive SkewStep : Type
  | up : SkewStep
  | down : SkewStep
  | left : SkewStep
  deriving DecidableEq

/-- Finite enumeration of `SkewStep`. -/
instance SkewStep.instFintype : Fintype SkewStep where
  elems := {.up, .down, .left}
  complete := by rintro (_ | _ | _) <;> simp

/-- Horizontal displacement of a `SkewStep`. -/
@[expose] def SkewStep.dx : SkewStep → ℤ
  | .up => 1
  | .down => 1
  | .left => -1

@[simp] theorem SkewStep.dx_up : SkewStep.up.dx = 1 := by rfl
@[simp] theorem SkewStep.dx_down : SkewStep.down.dx = 1 := by rfl
@[simp] theorem SkewStep.dx_left : SkewStep.left.dx = -1 := by rfl

/-- Vertical displacement of a `SkewStep`. -/
@[expose] def SkewStep.dy : SkewStep → ℤ
  | .up => 1
  | .down => -1
  | .left => -1

@[simp] theorem SkewStep.dy_up : SkewStep.up.dy = 1 := by rfl
@[simp] theorem SkewStep.dy_down : SkewStep.down.dy = -1 := by rfl
@[simp] theorem SkewStep.dy_left : SkewStep.left.dy = -1 := by rfl

/-- Displacement vector `(dx, dy) : ℤ × ℤ` of a `SkewStep`. -/
def SkewStep.delta (s : SkewStep) : ℤ × ℤ := (s.dx, s.dy)

/-- Lattice trajectory of a word of skew steps starting from `p : ℤ × ℤ`. -/
def skewTrajectoryFrom (p : ℤ × ℤ) : List SkewStep → List (ℤ × ℤ)
  | [] => [p]
  | s :: ws => p :: skewTrajectoryFrom (p.1 + s.dx, p.2 + s.dy) ws

/-- 2D lattice trajectory starting at `(0, 0)` of a word of skew steps. -/
def skewTrajectory (w : List SkewStep) : List (ℤ × ℤ) :=
  skewTrajectoryFrom (0, 0) w

/-- Height profile (`y`-coordinates along `skewTrajectory w`) of a word of skew steps. -/
def skewHeightProfile (w : List SkewStep) : List ℤ :=
  (skewTrajectory w).map Prod.snd

/-- Net height change across a word of skew steps. -/
def skewEndHeight : List SkewStep → ℤ
  | [] => 0
  | s :: ws => s.dy + skewEndHeight ws

@[simp] theorem skewEndHeight_nil : skewEndHeight [] = 0 := by rfl
@[simp] theorem skewEndHeight_cons (s : SkewStep) (ws : List SkewStep) :
    skewEndHeight (s :: ws) = s.dy + skewEndHeight ws := by rfl

@[simp] theorem skewEndHeight_append (w₁ w₂ : List SkewStep) :
    skewEndHeight (w₁ ++ w₂) = skewEndHeight w₁ + skewEndHeight w₂ := by
  induction w₁ with
  | nil => simp
  | cons s ws ih => simp [ih, add_assoc]

/-- Non-negativity of all heights visited starting from initial height `h : ℤ`. -/
def SkewNonnegFrom (h : ℤ) : List SkewStep → Prop
  | [] => 0 ≤ h
  | s :: ws => 0 ≤ h ∧ SkewNonnegFrom (h + s.dy) ws

@[simp] theorem skewNonnegFrom_nil (h : ℤ) : SkewNonnegFrom h [] ↔ 0 ≤ h := Iff.rfl
@[simp] theorem skewNonnegFrom_cons (h : ℤ) (s : SkewStep) (ws : List SkewStep) :
    SkewNonnegFrom h (s :: ws) ↔ 0 ≤ h ∧ SkewNonnegFrom (h + s.dy) ws := Iff.rfl

/-- Decision procedure for `SkewNonnegFrom`. -/
instance instDecidableSkewNonnegFrom :
    (h : ℤ) → (w : List SkewStep) → Decidable (SkewNonnegFrom h w)
  | h, [] => inferInstanceAs (Decidable (0 ≤ h))
  | h, s :: ws =>
    let _ := instDecidableSkewNonnegFrom (h + s.dy) ws
    inferInstanceAs (Decidable (0 ≤ h ∧ SkewNonnegFrom (h + s.dy) ws))

/-- Equivalence between `SkewNonnegFrom` and point-by-point non-negativity along
`skewTrajectoryFrom`. -/
theorem skewNonnegFrom_iff_trajectory {p : ℤ × ℤ} {w : List SkewStep} :
    SkewNonnegFrom p.2 w ↔ ∀ q ∈ skewTrajectoryFrom p w, 0 ≤ q.2 := by
  induction w generalizing p with
  | nil => simp [skewTrajectoryFrom]
  | cons s ws ih => simp [skewTrajectoryFrom, @ih (p.1 + s.dx, p.2 + s.dy)]

private lemma skewNonnegFrom_nonneg {h : ℤ} {w : List SkewStep} (hw : SkewNonnegFrom h w) :
    0 ≤ h := by cases w <;> simp at hw <;> omega

private lemma skewNonnegFrom_mono {h₁ h₂ : ℤ} (hle : h₁ ≤ h₂) {w : List SkewStep}
    (hw : SkewNonnegFrom h₁ w) : SkewNonnegFrom h₂ w := by
  induction w generalizing h₁ h₂ with
  | nil => simp at hw ⊢; omega
  | cons s ws ih => exact ⟨by have := hw.1; omega, ih (by omega) hw.2⟩

private lemma skewNonnegFrom_append {h : ℤ} {w₁ w₂ : List SkewStep} :
    SkewNonnegFrom h (w₁ ++ w₂) ↔
      SkewNonnegFrom h w₁ ∧ SkewNonnegFrom (h + skewEndHeight w₁) w₂ := by
  induction w₁ generalizing h with
  | nil =>
    simp only [List.nil_append, skewNonnegFrom_nil, skewEndHeight_nil, add_zero]
    exact ⟨fun hw ↦ ⟨skewNonnegFrom_nonneg hw, hw⟩, And.right⟩
  | cons s ws ih =>
    simp only [List.cons_append, skewNonnegFrom_cons, skewEndHeight_cons, ih]
    have hadd : h + (s.dy + skewEndHeight ws) = h + s.dy + skewEndHeight ws := by ring
    rw [hadd, and_assoc]

/-- Adjacent `UL`/`LU`-avoidance: no consecutive `[.up, .left]` or `[.left, .up]` steps. -/
def SkewNoULLU : List SkewStep → Prop
  | [] => True
  | [_] => True
  | .up :: .left :: _ => False
  | .left :: .up :: _ => False
  | _ :: s₂ :: rest => SkewNoULLU (s₂ :: rest)

/-- Decision procedure for `SkewNoULLU`. -/
def decSkewNoULLU : (w : List SkewStep) → Decidable (SkewNoULLU w)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | .up :: .left :: _ => isFalse not_false
  | .left :: .up :: _ => isFalse not_false
  | .up :: .up :: rest => decSkewNoULLU (.up :: rest)
  | .up :: .down :: rest => decSkewNoULLU (.down :: rest)
  | .down :: .up :: rest => decSkewNoULLU (.up :: rest)
  | .down :: .down :: rest => decSkewNoULLU (.down :: rest)
  | .down :: .left :: rest => decSkewNoULLU (.left :: rest)
  | .left :: .down :: rest => decSkewNoULLU (.down :: rest)
  | .left :: .left :: rest => decSkewNoULLU (.left :: rest)

/-- Decidability instance for `SkewNoULLU`. -/
instance instDecidableSkewNoULLU (w : List SkewStep) : Decidable (SkewNoULLU w) :=
  decSkewNoULLU w

private lemma skewNoULLU_tail {s : SkewStep} {ws : List SkewStep} (h : SkewNoULLU (s :: ws)) :
    SkewNoULLU ws := by
  cases ws with
  | nil => trivial
  | cons s₂ rest =>
    cases s <;> cases s₂ <;> simp only [SkewNoULLU] at h <;> exact h

private lemma mem_head_skewTrajectoryFrom (p : ℤ × ℤ) (w : List SkewStep) :
    p ∈ skewTrajectoryFrom p w := by
  cases w <;> simp [skewTrajectoryFrom]

private lemma sub_le_of_mem_skewTrajectoryFrom {p q : ℤ × ℤ} {w : List SkewStep}
    (hq : q ∈ skewTrajectoryFrom p w) : p.1 - p.2 ≤ q.1 - q.2 := by
  induction w generalizing p with
  | nil =>
    simp only [skewTrajectoryFrom, List.mem_singleton] at hq; subst hq; exact le_rfl
  | cons s ws ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_rfl
    · have hstep : p.1 - p.2 ≤ (p.1 + s.dx) - (p.2 + s.dy) := by cases s <;> simp; omega
      exact le_trans hstep (ih hq)

private lemma not_mem_of_up_skewTrajectoryFrom {ws : List SkewStep} {p₀ q : ℤ × ℤ}
    (hno : SkewNoULLU (.up :: ws)) (hdiff : q.1 - q.2 = p₀.1 - p₀.2) (hlt : p₀.2 < q.2) :
    p₀ ∉ skewTrajectoryFrom q ws := by
  induction ws generalizing q with
  | nil => simp only [skewTrajectoryFrom, List.mem_singleton]; rintro rfl; omega
  | cons s₂ rest ih =>
    simp only [skewTrajectoryFrom, List.mem_cons, not_or]
    refine ⟨by rintro rfl; omega, ?_⟩
    cases s₂ with
    | left => simp [SkewNoULLU] at hno
    | down =>
      intro hmem; have hle := sub_le_of_mem_skewTrajectoryFrom hmem; simp at hle; omega
    | up => exact ih hno (by simp; omega) (by simp; omega)

private lemma not_mem_of_left_skewTrajectoryFrom {ws : List SkewStep} {p₀ q : ℤ × ℤ}
    (hno : SkewNoULLU (.left :: ws)) (hdiff : q.1 - q.2 = p₀.1 - p₀.2) (hlt : q.2 < p₀.2) :
    p₀ ∉ skewTrajectoryFrom q ws := by
  induction ws generalizing q with
  | nil => simp only [skewTrajectoryFrom, List.mem_singleton]; rintro rfl; omega
  | cons s₂ rest ih =>
    simp only [skewTrajectoryFrom, List.mem_cons, not_or]
    refine ⟨by rintro rfl; omega, ?_⟩
    cases s₂ with
    | up => simp [SkewNoULLU] at hno
    | down =>
      intro hmem; have hle := sub_le_of_mem_skewTrajectoryFrom hmem; simp at hle; omega
    | left => exact ih hno (by simp; omega) (by simp; omega)

/-- Non-self-intersection of `skewTrajectoryFrom p w` is equivalent to `SkewNoULLU w`. -/
theorem nodup_skewTrajectoryFrom_iff (p : ℤ × ℤ) (w : List SkewStep) :
    (skewTrajectoryFrom p w).Nodup ↔ SkewNoULLU w := by
  induction w generalizing p with
  | nil => simp [skewTrajectoryFrom, SkewNoULLU]
  | cons s ws ih =>
    rw [skewTrajectoryFrom, List.nodup_cons, ih]
    constructor
    · rintro ⟨hnotmem, hno_ws⟩
      cases ws with
      | nil => trivial
      | cons s₂ rest =>
        cases s <;> cases s₂ <;> simp only [SkewNoULLU] at hno_ws ⊢
        all_goals try exact hno_ws
        · apply hnotmem
          simp only [skewTrajectoryFrom, SkewStep.dx_up, SkewStep.dy_up, SkewStep.dx_left,
            SkewStep.dy_left, List.mem_cons]
          right
          have hp : (p.1 + 1 + -1, p.2 + 1 + -1) = p := Prod.ext (by omega) (by omega)
          rw [hp]
          exact mem_head_skewTrajectoryFrom p rest
        · apply hnotmem
          simp only [skewTrajectoryFrom, SkewStep.dx_up, SkewStep.dy_up, SkewStep.dx_left,
            SkewStep.dy_left, List.mem_cons]
          right
          have hp : (p.1 + -1 + 1, p.2 + -1 + 1) = p := Prod.ext (by omega) (by omega)
          rw [hp]
          exact mem_head_skewTrajectoryFrom p rest
    · intro hno
      refine ⟨?_, skewNoULLU_tail hno⟩
      cases s with
      | up => exact not_mem_of_up_skewTrajectoryFrom hno (by simp) (by simp)
      | left => exact not_mem_of_left_skewTrajectoryFrom hno (by simp) (by simp)
      | down =>
        intro hmem; have hle := sub_le_of_mem_skewTrajectoryFrom hmem; simp at hle; omega

/-- Geometric non-self-intersection `(skewTrajectory w).Nodup` is equivalent to adjacent
`UL`/`LU`-avoidance `SkewNoULLU w`. -/
theorem nodup_skewTrajectory_iff (w : List SkewStep) :
    (skewTrajectory w).Nodup ↔ SkewNoULLU w :=
  nodup_skewTrajectoryFrom_iff (0, 0) w

/-- Equivalence between geometric non-self-intersection and `UL`/`LU`-avoidance for non-negative
skew paths ending at height `0`. -/
theorem skewDyck_nodup_iff_noULLU {w : List SkewStep}
    (_hnonneg : SkewNonnegFrom 0 w) (_hend : skewEndHeight w = 0) :
    (skewTrajectory w).Nodup ↔ SkewNoULLU w :=
  nodup_skewTrajectory_iff w

/-- Predicate characterizing skew Dyck words (of any semilength): non-negative height profile,
ending at height `0`, and avoiding `UL`/`LU` (equivalently, non-self-intersecting). -/
def IsSkewDyckWord (w : List SkewStep) : Prop :=
  SkewNonnegFrom 0 w ∧ skewEndHeight w = 0 ∧ SkewNoULLU w

/-- Definitional expansion of `IsSkewDyckWord`. -/
theorem isSkewDyckWord_def (w : List SkewStep) :
    IsSkewDyckWord w ↔ SkewNonnegFrom 0 w ∧ skewEndHeight w = 0 ∧ SkewNoULLU w := Iff.rfl

/-- Geometric characterization of `IsSkewDyckWord` via `(skewTrajectory w).Nodup`. -/
theorem isSkewDyckWord_iff_nodup (w : List SkewStep) :
    IsSkewDyckWord w ↔
      (∀ q ∈ skewTrajectory w, 0 ≤ q.2) ∧ skewEndHeight w = 0 ∧ (skewTrajectory w).Nodup := by
  rw [isSkewDyckWord_def, skewTrajectory, ← skewNonnegFrom_iff_trajectory,
    ← nodup_skewTrajectoryFrom_iff (0, 0)]

/-- Decidability instance for `IsSkewDyckWord`. -/
instance instDecidableIsSkewDyckWord (w : List SkewStep) : Decidable (IsSkewDyckWord w) :=
  inferInstanceAs (Decidable (SkewNonnegFrom 0 w ∧ skewEndHeight w = 0 ∧ SkewNoULLU w))

/-- Skew Dyck paths of semilength `n` (`2 * n` steps starting at `(0, 0)`, staying at `y ≥ 0`,
ending at `y = 0`, and non-self-intersecting / `UL, LU`-avoiding). -/
@[ext]
structure SkewDyckPath (n : ℕ) : Type where
  /-- Underlying list of `2 * n` steps. -/
  steps : List SkewStep
  /-- Length condition `steps.length = 2 * n`. -/
  length_steps : steps.length = 2 * n
  /-- Proof that `steps` is a valid skew Dyck word. -/
  isSkewDyck : IsSkewDyckWord steps
  deriving DecidableEq

/-- Constructive finite enumeration of `SkewDyckPath n` via `(Fin (2 * n) → SkewStep)`. -/
instance SkewDyckPath.instFintype (n : ℕ) : Fintype (SkewDyckPath n) where
  elems :=
    ((Finset.univ : Finset (Fin (2 * n) → SkewStep)).filter
      fun f ↦ IsSkewDyckWord (List.ofFn f)).attach.map
      ⟨fun x ↦ ⟨List.ofFn x.1, List.length_ofFn, by exact (Finset.mem_filter.mp x.2).2⟩,
        fun _ _ h ↦ Subtype.ext (List.ofFn_injective (congrArg SkewDyckPath.steps h))⟩
  complete p := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_univ]
    let f : Fin (2 * n) → SkewStep := fun i ↦ p.steps[i.1]'(by rw [p.length_steps]; exact i.2)
    have hf : List.ofFn f = p.steps :=
      List.ext_getElem (by simp [p.length_steps]) fun _ _ _ ↦ by simp [f]
    exact ⟨f, hf.symm ▸ p.isSkewDyck, SkewDyckPath.ext hf⟩

/-! ### Deutsch–Munarini–Rinaldi contour-walk bijection -/

mutual
/-- Contour walk on a `RawMarkedOrderedTree`: walking down an edge emits `.up`, walking up an
unmarked edge emits `.down`, and walking up a marked rightmost edge emits `.left`. -/
def RawMarkedOrderedTree.contourWalk : RawMarkedOrderedTree → List SkewStep
  | .node cs m => RawMarkedOrderedTree.contourWalkChildren cs m

/-- Contour walk across a list of child subtrees with rightmost-edge mark `m`. -/
def RawMarkedOrderedTree.contourWalkChildren : List RawMarkedOrderedTree → Bool → List SkewStep
  | [], _ => []
  | [last], true => [.up] ++ last.contourWalk ++ [.left]
  | [last], false => [.up] ++ last.contourWalk ++ [.down]
  | first :: second :: rest, m =>
    [.up] ++ first.contourWalk ++ [.down] ++
      RawMarkedOrderedTree.contourWalkChildren (second :: rest) m
end

/-- Deutsch–Munarini–Rinaldi contour walk of a `MarkedOrderedTree` (Section 4). -/
def MarkedOrderedTree.contourWalk (t : MarkedOrderedTree) : List SkewStep :=
  t.raw.contourWalk

@[simp] theorem MarkedOrderedTree.contourWalk_corolla :
    MarkedOrderedTree.corolla.contourWalk = [] := by rfl

@[simp] theorem MarkedOrderedTree.contourWalk_unaryMarked (c : MarkedOrderedTree)
    (hc : c ≠ .corolla) :
    (MarkedOrderedTree.unaryMarked c hc).contourWalk = [.up] ++ c.contourWalk ++ [.left] := by
  rw [MarkedOrderedTree.contourWalk, MarkedOrderedTree.raw_unaryMarked]
  rfl

@[simp] theorem MarkedOrderedTree.contourWalk_consLeft (l r : MarkedOrderedTree) :
    (MarkedOrderedTree.consLeft l r).contourWalk =
      [.up] ++ l.contourWalk ++ [.down] ++ r.contourWalk := by
  by_cases hr : r = .corolla
  · subst hr
    rw [MarkedOrderedTree.contourWalk, MarkedOrderedTree.raw_consLeft_corolla,
      MarkedOrderedTree.contourWalk_corolla, List.append_nil]
    rfl
  · obtain ⟨second, rest, hr_raw, hcons_raw⟩ := MarkedOrderedTree.raw_consLeft_of_ne_corolla l hr
    rw [MarkedOrderedTree.contourWalk, hcons_raw,
      show r.contourWalk = r.raw.contourWalk from rfl, hr_raw]
    rfl

private def ubToSkewWord (u : UnaryBinaryTree (Fin 1)) : List SkewStep :=
  UnaryBinaryTree.recOn' u []
    (fun _ _ _ ih ↦ [.up] ++ ih ++ [.left])
    (fun _ _ ihl ihr ↦ [.up] ++ ihl ++ [.down] ++ ihr)

private lemma ubToSkewWord_nil : ubToSkewWord .nil = [] := by simp [ubToSkewWord]

private lemma ubToSkewWord_unary (c : Fin 1) (child : UnaryBinaryTree (Fin 1))
    (hne : child ≠ .nil) :
    ubToSkewWord (.unary c child hne) = [.up] ++ ubToSkewWord child ++ [.left] := by
  simp [ubToSkewWord]

private lemma ubToSkewWord_bin (l r : UnaryBinaryTree (Fin 1)) :
    ubToSkewWord (.bin l r) = [.up] ++ ubToSkewWord l ++ [.down] ++ ubToSkewWord r := by
  simp [ubToSkewWord]

private lemma contourWalk_symm_eq_ubToSkewWord (u : UnaryBinaryTree (Fin 1)) :
    (markedOrderedTreeEquivUnaryBinary.symm u).contourWalk = ubToSkewWord u := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => simp [ubToSkewWord_nil]
  | unary c child hne ih =>
    rw [markedOrderedTreeEquivUnaryBinary_symm_unary, MarkedOrderedTree.contourWalk_unaryMarked,
      ubToSkewWord_unary, ih]
  | bin l r ihl ihr =>
    rw [markedOrderedTreeEquivUnaryBinary_symm_bin, MarkedOrderedTree.contourWalk_consLeft,
      ubToSkewWord_bin, ihl, ihr]

private lemma contourWalk_eq_ubToSkewWord (t : MarkedOrderedTree) :
    t.contourWalk = ubToSkewWord (markedOrderedTreeEquivUnaryBinary t) := by
  simpa using contourWalk_symm_eq_ubToSkewWord (markedOrderedTreeEquivUnaryBinary t)

private lemma length_ubToSkewWord (u : UnaryBinaryTree (Fin 1)) :
    (ubToSkewWord u).length = 2 * u.numNodes := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => simp [ubToSkewWord_nil]
  | unary c child hne ih =>
    rw [ubToSkewWord_unary, UnaryBinaryTree.numNodes_unary]; simp [ih]; omega
  | bin l r ihl ihr =>
    rw [ubToSkewWord_bin, UnaryBinaryTree.numNodes_bin]; simp [ihl, ihr]; omega

private lemma ubToSkewWord_head_tail {u : UnaryBinaryTree (Fin 1)} (hu : u ≠ .nil) :
    (∃ tail, ubToSkewWord u = .up :: tail) ∧
      ∃ init last, ubToSkewWord u = init ++ [last] ∧ last ≠ .up := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => exact absurd rfl hu
  | unary c child hne _ =>
    rw [ubToSkewWord_unary]
    exact ⟨⟨ubToSkewWord child ++ [.left], rfl⟩,
      ⟨.up :: ubToSkewWord child, .left, rfl, by simp⟩⟩
  | bin l r _ ihr =>
    rw [ubToSkewWord_bin]
    refine ⟨⟨ubToSkewWord l ++ [.down] ++ ubToSkewWord r, by simp⟩, ?_⟩
    by_cases hr : r = .nil
    · subst hr; rw [ubToSkewWord_nil, List.append_nil]
      exact ⟨.up :: ubToSkewWord l, .down, rfl, by simp⟩
    · obtain ⟨_, init_r, last_r, hr_eq, hlast⟩ := ihr hr
      exact ⟨(.up :: ubToSkewWord l ++ [.down]) ++ init_r, last_r, by simp [hr_eq], hlast⟩

private lemma skewNoULLU_append_down (w₁ w₂ : List SkewStep)
    (h₁ : SkewNoULLU w₁) (h₂ : SkewNoULLU w₂) :
    SkewNoULLU (w₁ ++ .down :: w₂) := by
  induction w₁ with
  | nil =>
    cases w₂ with
    | nil => trivial
    | cons _ _ => simpa [SkewNoULLU] using h₂
  | cons a ws ih =>
    cases ws with
    | nil =>
      cases a <;>
        (cases w₂ with
         | nil => trivial
         | cons _ _ => simpa [SkewNoULLU] using h₂)
    | cons b rest => cases a <;> cases b <;> simp only [SkewNoULLU] at h₁ <;> exact ih h₁

private lemma skewNoULLU_up_cons {w : List SkewStep} (hw : SkewNoULLU w)
    (hhead : ∀ tail, w ≠ .left :: tail) : SkewNoULLU (.up :: w) := by
  rcases w with _ | ⟨_ | _ | _, rest⟩
  · trivial
  · exact hw
  · exact hw
  · exact absurd rfl (hhead rest)

private lemma skewNoULLU_snoc_left {w : List SkewStep} (hw : SkewNoULLU w)
    (hlast : ∀ init, w ≠ init ++ [.up]) : SkewNoULLU (w ++ [.left]) := by
  induction w with
  | nil => trivial
  | cons a ws ih =>
    cases ws with
    | nil =>
      cases a with
      | up => exact absurd rfl (hlast [])
      | down => trivial
      | left => trivial
    | cons b rest =>
      have hlast' : ∀ init, b :: rest ≠ init ++ [.up] := fun init h ↦
        hlast (a :: init) (by simp [h])
      cases a <;> cases b <;> simp only [SkewNoULLU] at hw <;> exact ih hw hlast'

private lemma append_singleton_inj_skew {α : Type*} {xs₁ xs₂ : List α} {y₁ y₂ : α}
    (h : xs₁ ++ [y₁] = xs₂ ++ [y₂]) : xs₁ = xs₂ ∧ y₁ = y₂ := by
  have hlen : xs₁.length = xs₂.length := by
    have h1 := congrArg List.length h
    rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton] at h1
    omega
  obtain ⟨hxs, hy⟩ := List.append_inj h hlen
  exact ⟨hxs, by simpa using hy⟩

private lemma isSkewDyckWord_ubToSkewWord (u : UnaryBinaryTree (Fin 1)) :
    IsSkewDyckWord (ubToSkewWord u) := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => simp [ubToSkewWord_nil, IsSkewDyckWord, SkewNoULLU]
  | unary c child hne ih =>
    obtain ⟨hnonneg, hend, hno⟩ := ih
    obtain ⟨⟨tail, hhead⟩, ⟨init, last, hlast_eq, hlast_ne⟩⟩ := ubToSkewWord_head_tail hne
    rw [ubToSkewWord_unary, isSkewDyckWord_def]
    refine ⟨?_, by simp [hend], ?_⟩
    · have hassoc : [.up] ++ ubToSkewWord child ++ [.left] =
          .up :: (ubToSkewWord child ++ [.left]) := rfl
      rw [hassoc, skewNonnegFrom_cons, zero_add, skewNonnegFrom_append, hend]
      exact ⟨le_rfl, skewNonnegFrom_mono (by simp) hnonneg, by simp⟩
    · have h1 : SkewNoULLU (.up :: ubToSkewWord child) :=
        skewNoULLU_up_cons hno (by rw [hhead]; simp)
      simpa using skewNoULLU_snoc_left h1 (fun init' heq ↦ hlast_ne
        (append_singleton_inj_skew (show init' ++ [.up] = (.up :: init) ++ [last] by
          rw [← heq, hlast_eq]; rfl)).2.symm)
  | bin l r ihl ihr =>
    obtain ⟨hnonneg_l, hend_l, hno_l⟩ := ihl
    obtain ⟨hnonneg_r, hend_r, hno_r⟩ := ihr
    rw [ubToSkewWord_bin, isSkewDyckWord_def]
    refine ⟨?_, by simp [hend_l, hend_r], ?_⟩
    · have hassoc : [.up] ++ ubToSkewWord l ++ [.down] ++ ubToSkewWord r =
          .up :: (ubToSkewWord l ++ (.down :: ubToSkewWord r)) := by simp
      rw [hassoc, skewNonnegFrom_cons, zero_add, skewNonnegFrom_append, hend_l,
        skewNonnegFrom_cons]
      exact ⟨le_rfl, skewNonnegFrom_mono (by simp) hnonneg_l, by simp, by simpa using hnonneg_r⟩
    · have hmid : SkewNoULLU (ubToSkewWord l ++ .down :: ubToSkewWord r) :=
        skewNoULLU_append_down _ _ hno_l hno_r
      have hhead : ∀ tail, ubToSkewWord l ++ .down :: ubToSkewWord r ≠ .left :: tail := by
        intro tail heq
        by_cases hl : l = .nil
        · subst hl; simp [ubToSkewWord_nil] at heq
        · obtain ⟨⟨t_l, ht_l⟩, _⟩ := ubToSkewWord_head_tail hl; rw [ht_l] at heq; simp at heq
      simpa [List.append_assoc] using skewNoULLU_up_cons hmid hhead

private inductive ReturnSplit : Type
  | mk (w₁ : List SkewStep) (ret : SkewStep) (w₂ : List SkewStep) : ReturnSplit

private def splitAtReturn : ℕ → List SkewStep → Option ReturnSplit
  | 0, .down :: rest => some (.mk [] .down rest)
  | 0, .left :: rest => some (.mk [] .left rest)
  | d, .up :: rest =>
    match splitAtReturn (d + 1) rest with
    | none => none
    | some (.mk w₁ r w₂) => some (.mk (.up :: w₁) r w₂)
  | d + 1, .down :: rest =>
    match splitAtReturn d rest with
    | none => none
    | some (.mk w₁ r w₂) => some (.mk (.down :: w₁) r w₂)
  | d + 1, .left :: rest =>
    match splitAtReturn d rest with
    | none => none
    | some (.mk w₁ r w₂) => some (.mk (.left :: w₁) r w₂)
  | _, [] => none

private lemma splitAtReturn_ubToSkewWord_append (u : UnaryBinaryTree (Fin 1)) :
    ∀ (d : ℕ) (rest : List SkewStep),
      splitAtReturn d (ubToSkewWord u ++ rest) =
        match splitAtReturn d rest with
        | none => none
        | some (.mk v ret w₂) => some (.mk (ubToSkewWord u ++ v) ret w₂) := by
  induction u using UnaryBinaryTree.recOn' with
  | nil =>
    intro d rest; rw [ubToSkewWord_nil, List.nil_append]
    cases splitAtReturn d rest with
    | none => rfl
    | some sp => cases sp; rfl
  | unary c child hne ih =>
    intro d rest
    have heq : ubToSkewWord (.unary c child hne) ++ rest =
        .up :: (ubToSkewWord child ++ (.left :: rest)) := by simp [ubToSkewWord_unary]
    rw [heq, splitAtReturn, ih (d + 1) (.left :: rest), splitAtReturn]
    cases splitAtReturn d rest with
    | none => rfl
    | some sp => cases sp; simp [ubToSkewWord_unary]
  | bin l r ihl ihr =>
    intro d rest
    have heq : ubToSkewWord (.bin l r) ++ rest =
        .up :: (ubToSkewWord l ++ (.down :: (ubToSkewWord r ++ rest))) := by simp [ubToSkewWord_bin]
    rw [heq, splitAtReturn, ihl (d + 1) (.down :: (ubToSkewWord r ++ rest)), splitAtReturn,
      ihr d rest]
    cases splitAtReturn d rest with
    | none => rfl
    | some sp => cases sp; simp [ubToSkewWord_bin]

private lemma skewNoULLU_of_sublist_prefix {w₁ w₂ : List SkewStep}
    (h : SkewNoULLU (w₁ ++ w₂)) : SkewNoULLU w₁ := by
  induction w₁ with
  | nil => trivial
  | cons a ws ih =>
    cases ws with
    | nil => trivial
    | cons b rest =>
      cases a <;> cases b <;> simp only [List.cons_append, SkewNoULLU] at h ⊢ <;> exact ih h

private lemma skewNoULLU_of_sublist_suffix {w₁ w₂ : List SkewStep}
    (h : SkewNoULLU (w₁ ++ w₂)) : SkewNoULLU w₂ := by
  induction w₁ with
  | nil => exact h
  | cons _ _ ih => exact ih (skewNoULLU_tail h)

private lemma splitAtReturn_spec :
    ∀ (ws : List SkewStep) (d : ℕ),
      SkewNonnegFrom (d + 1) ws → (d + 1 : ℤ) + skewEndHeight ws = 0 →
        ∃ w₁ ret w₂,
          splitAtReturn d ws = some (.mk w₁ ret w₂) ∧
          ws = w₁ ++ ret :: w₂ ∧
          (ret = .down ∨ ret = .left) ∧
          SkewNonnegFrom d w₁ ∧
          skewEndHeight w₁ = -(d : ℤ) ∧
          SkewNonnegFrom 0 w₂ ∧
          skewEndHeight w₂ = 0 := by
  intro ws
  induction ws with
  | nil => intro d _ hend; simp at hend; omega
  | cons s rest ih =>
    intro d hnonneg hend
    rw [skewNonnegFrom_cons] at hnonneg
    rw [skewEndHeight_cons] at hend
    cases s with
    | up =>
      have hd1 : (d + 1 : ℤ) + SkewStep.up.dy = ((d + 1 : ℕ) + 1 : ℤ) := by simp
      have hend' : ((d + 1 : ℕ) + 1 : ℤ) + skewEndHeight rest = 0 := by
        simp at hend; push_cast; omega
      obtain ⟨w₁, ret, w₂, hsp, hcat, hret, hn₁, he₁, hn₂, he₂⟩ :=
        ih (d + 1) (hd1 ▸ hnonneg.2) hend'
      refine ⟨.up :: w₁, ret, w₂, by simp [splitAtReturn, hsp], by simp [hcat], hret, ?_, ?_,
        hn₂, he₂⟩
      · rw [skewNonnegFrom_cons]; exact ⟨by omega, by simpa using hn₁⟩
      · rw [skewEndHeight_cons, he₁]; simp
    | down =>
      cases d with
      | zero =>
        refine ⟨[], .down, rest, rfl, rfl, Or.inl rfl, by simp, by simp, ?_, ?_⟩
        · simpa using hnonneg.2
        · simp at hend; omega
      | succ d' =>
        have hd1 : ((d' + 1 : ℕ) + 1 : ℤ) + SkewStep.down.dy = (d' + 1 : ℤ) := by simp
        have hend' : (d' + 1 : ℤ) + skewEndHeight rest = 0 := by
          simp at hend; omega
        obtain ⟨w₁, ret, w₂, hsp, hcat, hret, hn₁, he₁, hn₂, he₂⟩ :=
          ih d' (hd1 ▸ hnonneg.2) hend'
        refine ⟨.down :: w₁, ret, w₂, by simp [splitAtReturn, hsp], by simp [hcat], hret, ?_, ?_,
          hn₂, he₂⟩
        · rw [skewNonnegFrom_cons]
          exact ⟨by omega, by simpa [show (d' + 1 : ℤ) + -1 = d' by ring] using hn₁⟩
        · rw [skewEndHeight_cons, he₁]; simp
    | left =>
      cases d with
      | zero =>
        refine ⟨[], .left, rest, rfl, rfl, Or.inr rfl, by simp, by simp, ?_, ?_⟩
        · simpa using hnonneg.2
        · simp at hend; omega
      | succ d' =>
        have hd1 : ((d' + 1 : ℕ) + 1 : ℤ) + SkewStep.left.dy = (d' + 1 : ℤ) := by simp
        have hend' : (d' + 1 : ℤ) + skewEndHeight rest = 0 := by
          simp at hend; omega
        obtain ⟨w₁, ret, w₂, hsp, hcat, hret, hn₁, he₁, hn₂, he₂⟩ :=
          ih d' (hd1 ▸ hnonneg.2) hend'
        refine ⟨.left :: w₁, ret, w₂, by simp [splitAtReturn, hsp], by simp [hcat], hret, ?_, ?_,
          hn₂, he₂⟩
        · rw [skewNonnegFrom_cons]
          exact ⟨by omega, by simpa [show (d' + 1 : ℤ) + -1 = d' by ring] using hn₁⟩
        · rw [skewEndHeight_cons, he₁]; simp

private lemma length_le_of_splitAtReturn :
    ∀ {ws : List SkewStep} {d : ℕ} {w₁ w₂ : List SkewStep} {ret : SkewStep},
      splitAtReturn d ws = some (.mk w₁ ret w₂) →
      w₁.length ≤ ws.length ∧ w₂.length ≤ ws.length := by
  intro ws
  induction ws with
  | nil => intro d w₁ w₂ ret h; simp [splitAtReturn] at h
  | cons s rest ih =>
    intro d w₁ w₂ ret h
    cases s with
    | up =>
      rw [splitAtReturn] at h
      cases hsp : splitAtReturn (d + 1) rest with
      | none => rw [hsp] at h; simp at h
      | some sp =>
        rcases sp with ⟨u₁, r', u₂⟩
        rw [hsp] at h
        simp only [Option.some.injEq, ReturnSplit.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have ⟨h₁, h₂⟩ := ih hsp; simp; omega
    | down =>
      cases d with
      | zero =>
        simp only [splitAtReturn, Option.some.injEq, ReturnSplit.mk.injEq] at h
        rcases h with ⟨rfl, _, rfl⟩; simp
      | succ d' =>
        rw [splitAtReturn] at h
        cases hsp : splitAtReturn d' rest with
        | none => rw [hsp] at h; simp at h
        | some sp =>
          rcases sp with ⟨u₁, r', u₂⟩
          rw [hsp] at h
          simp only [Option.some.injEq, ReturnSplit.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have ⟨h₁, h₂⟩ := ih hsp; simp; omega
    | left =>
      cases d with
      | zero =>
        simp only [splitAtReturn, Option.some.injEq, ReturnSplit.mk.injEq] at h
        rcases h with ⟨rfl, _, rfl⟩; simp
      | succ d' =>
        rw [splitAtReturn] at h
        cases hsp : splitAtReturn d' rest with
        | none => rw [hsp] at h; simp at h
        | some sp =>
          rcases sp with ⟨u₁, r', u₂⟩
          rw [hsp] at h
          simp only [Option.some.injEq, ReturnSplit.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have ⟨h₁, h₂⟩ := ih hsp; simp; omega

private def skewWordToUBAux : ℕ → List SkewStep → UnaryBinaryTree (Fin 1)
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | fuel + 1, .up :: rest =>
    match splitAtReturn 0 rest with
    | some (.mk w₁ .left _) =>
      let c := skewWordToUBAux fuel w₁
      if hc : c = .nil then .nil else .unary 0 c hc
    | some (.mk w₁ .down w₂) =>
      .bin (skewWordToUBAux fuel w₁) (skewWordToUBAux fuel w₂)
    | _ => .nil
  | _ + 1, _ :: _ => .nil

private lemma skewWordToUBAux_eq_of_le :
    ∀ {f₁ f₂ : ℕ} {w : List SkewStep},
      w.length ≤ f₁ → w.length ≤ f₂ → skewWordToUBAux f₁ w = skewWordToUBAux f₂ w := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ w hf₁ _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf₁)
    cases f₂ <;> rfl
  | succ f₁ ih =>
    intro f₂ w hf₁ hf₂
    cases w with
    | nil => cases f₂ <;> rfl
    | cons s rest =>
      cases f₂ with
      | zero => simp at hf₂
      | succ f₂ =>
        cases s with
        | down => rfl
        | left => rfl
        | up =>
          simp only [skewWordToUBAux]
          cases hsp : splitAtReturn 0 rest with
          | none => rfl
          | some sp =>
            rcases sp with ⟨w₁, ret, w₂⟩
            have ⟨hle₁, hle₂⟩ := length_le_of_splitAtReturn hsp
            have hw₁_f₁ : w₁.length ≤ f₁ := by simp at hf₁; omega
            have hw₁_f₂ : w₁.length ≤ f₂ := by simp at hf₂; omega
            have hw₂_f₁ : w₂.length ≤ f₁ := by simp at hf₁; omega
            have hw₂_f₂ : w₂.length ≤ f₂ := by simp at hf₂; omega
            cases ret with
            | up => rfl
            | left => simp [ih hw₁_f₁ hw₁_f₂]
            | down => simp [ih hw₁_f₁ hw₁_f₂, ih hw₂_f₁ hw₂_f₂]

private def skewWordToUB (w : List SkewStep) : UnaryBinaryTree (Fin 1) :=
  skewWordToUBAux w.length w

private lemma skewWordToUB_up_of_left {rest w₁ w₂ : List SkewStep}
    (hsp : splitAtReturn 0 rest = some (.mk w₁ .left w₂)) :
    skewWordToUB (.up :: rest) =
      let c := skewWordToUB w₁
      if hc : c = .nil then .nil else .unary 0 c hc := by
  have ⟨hle₁, _⟩ := length_le_of_splitAtReturn hsp
  simp only [skewWordToUB, List.length_cons, skewWordToUBAux, hsp,
    skewWordToUBAux_eq_of_le hle₁ le_rfl]
  by_cases h : skewWordToUBAux w₁.length w₁ = .nil <;> simp [h]

private lemma skewWordToUB_up_of_down {rest w₁ w₂ : List SkewStep}
    (hsp : splitAtReturn 0 rest = some (.mk w₁ .down w₂)) :
    skewWordToUB (.up :: rest) = .bin (skewWordToUB w₁) (skewWordToUB w₂) := by
  have ⟨hle₁, hle₂⟩ := length_le_of_splitAtReturn hsp
  simp only [skewWordToUB, List.length_cons, skewWordToUBAux, hsp]
  rw [skewWordToUBAux_eq_of_le hle₁ le_rfl, skewWordToUBAux_eq_of_le hle₂ le_rfl]

private lemma skewWordToUB_ubToSkewWord (u : UnaryBinaryTree (Fin 1)) :
    skewWordToUB (ubToSkewWord u) = u := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => rw [ubToSkewWord_nil]; rfl
  | unary c child hne ih =>
    obtain rfl := Fin.eq_zero c
    have hsp : splitAtReturn 0 (ubToSkewWord child ++ [.left]) =
        some (.mk (ubToSkewWord child) .left []) := by
      simpa [splitAtReturn] using splitAtReturn_ubToSkewWord_append child 0 [.left]
    have hassoc : ubToSkewWord (.unary 0 child hne) = .up :: (ubToSkewWord child ++ [.left]) := by
      simp [ubToSkewWord_unary]
    rw [hassoc, skewWordToUB_up_of_left hsp]
    simp [ih, hne]
  | bin l r ihl ihr =>
    have hsp : splitAtReturn 0 (ubToSkewWord l ++ .down :: ubToSkewWord r) =
        some (.mk (ubToSkewWord l) .down (ubToSkewWord r)) := by
      simpa [splitAtReturn] using splitAtReturn_ubToSkewWord_append l 0 (.down :: ubToSkewWord r)
    have hassoc : ubToSkewWord (.bin l r) = .up :: (ubToSkewWord l ++ .down :: ubToSkewWord r) := by
      simp [ubToSkewWord_bin]
    rw [hassoc, skewWordToUB_up_of_down hsp, ihl, ihr]

private lemma first_step_up_of_skewNonnegFrom {s : SkewStep} {rest : List SkewStep}
    (h : SkewNonnegFrom 0 (s :: rest)) : s = .up := by
  have h0 := skewNonnegFrom_nonneg ((skewNonnegFrom_cons 0 s rest).mp h).2
  cases s <;> simp at h0 ⊢

private lemma ubToSkewWord_skewWordToUB (w : List SkewStep) (hw : IsSkewDyckWord w) :
    ubToSkewWord (skewWordToUB w) = w := by
  suffices ∀ m (w : List SkewStep), w.length = m → IsSkewDyckWord w →
      ubToSkewWord (skewWordToUB w) = w from
    this w.length w rfl hw
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro (_ | ⟨s, rest⟩) rfl ⟨hnonneg, hend, hno⟩
    · exact ubToSkewWord_nil
    · obtain rfl := first_step_up_of_skewNonnegFrom hnonneg
      rw [skewNonnegFrom_cons] at hnonneg
      rw [skewEndHeight_cons] at hend
      obtain ⟨w₁, ret, w₂, hsp, hcat, hret, hn₁, he₁, hn₂, he₂⟩ :=
        splitAtReturn_spec rest 0 (by simpa using hnonneg.2) (by simp at hend; omega)
      have ⟨hle₁, hle₂⟩ := length_le_of_splitAtReturn hsp
      have hno_tail : SkewNoULLU (w₁ ++ ret :: w₂) := hcat ▸ skewNoULLU_tail hno
      have hdw₁ : IsSkewDyckWord w₁ :=
        ⟨hn₁, by simpa using he₁, skewNoULLU_of_sublist_prefix hno_tail⟩
      have hdw₂ : IsSkewDyckWord w₂ :=
        ⟨hn₂, he₂, skewNoULLU_of_sublist_suffix (w₁ := w₁ ++ [ret]) (by simpa using hno_tail)⟩
      have ih₁ := ih w₁.length (by simp; omega) w₁ rfl hdw₁
      have ih₂ := ih w₂.length (by simp; omega) w₂ rfl hdw₂
      rcases hret with rfl | rfl
      · rw [skewWordToUB_up_of_down hsp]
        simp [ubToSkewWord_bin, ih₁, ih₂, hcat]
      · have hw₁_ne : w₁ ≠ [] := by
          rintro rfl; rw [List.nil_append] at hcat; rw [hcat] at hno; simp [SkewNoULLU] at hno
        have hw₂_nil : w₂ = [] := by
          rcases w₂ with _ | ⟨s₂, tail₂⟩
          · rfl
          · obtain rfl := first_step_up_of_skewNonnegFrom hn₂
            have h1 : SkewNoULLU (w₁ ++ ([.left, .up] ++ tail₂)) := by simpa using hno_tail
            have h2 := skewNoULLU_of_sublist_suffix h1
            simp [SkewNoULLU] at h2
        have hc_ne : skewWordToUB w₁ ≠ .nil := fun hnil ↦
          hw₁_ne (by rw [hnil, ubToSkewWord_nil] at ih₁; exact ih₁.symm)
        rw [skewWordToUB_up_of_left hsp]
        simp [hc_ne, ubToSkewWord_unary, ih₁, hcat, hw₂_nil]

/-- Explicit Deutsch–Munarini–Rinaldi contour-walk bijection between marked ordered trees with
`n + 1` nodes and skew Dyck paths of semilength `n` (`2 * n` steps). -/
def markedTreeEquivSkewDyckPath (n : ℕ) :
    {t : MarkedOrderedTree // t.numNodes = n + 1} ≃ SkewDyckPath n where
  toFun x :=
    ⟨x.1.contourWalk, by
      rw [contourWalk_eq_ubToSkewWord, length_ubToSkewWord]
      have := numNodes_markedOrderedTreeEquivUnaryBinary x.1; omega, by
      rw [contourWalk_eq_ubToSkewWord]; exact isSkewDyckWord_ubToSkewWord _⟩
  invFun p :=
    ⟨markedOrderedTreeEquivUnaryBinary.symm (skewWordToUB p.steps), by
      rw [numNodes_markedOrderedTreeEquivUnaryBinary_symm]
      have hlen := length_ubToSkewWord (skewWordToUB p.steps)
      rw [ubToSkewWord_skewWordToUB p.steps p.isSkewDyck, p.length_steps] at hlen
      omega⟩
  left_inv x := by
    apply Subtype.ext; dsimp
    rw [contourWalk_eq_ubToSkewWord, skewWordToUB_ubToSkewWord, Equiv.symm_apply_apply]
  right_inv p := by
    apply SkewDyckPath.ext; dsimp
    rw [contourWalk_symm_eq_ubToSkewWord, ubToSkewWord_skewWordToUB p.steps p.isSkewDyck]

@[simp] theorem steps_markedTreeEquivSkewDyckPath (n : ℕ)
    (x : {t : MarkedOrderedTree // t.numNodes = n + 1}) :
    (markedTreeEquivSkewDyckPath n x).steps = x.1.contourWalk := by rfl

/-- Cardinality of `SkewDyckPath n` equals `markedTreeCount (n + 1)` (`= unaryBinaryCount 1 n`). -/
theorem card_skewDyckPath (n : ℕ) :
    Fintype.card (SkewDyckPath n) = markedTreeCount (n + 1) := by
  rw [← Finset.card_univ, markedTreeCount_def]
  refine Finset.card_bij (fun p _ ↦ ((markedTreeEquivSkewDyckPath n).symm p).1)
    (fun p _ ↦ mem_markedTreesOfNumNodesEq.mpr ((markedTreeEquivSkewDyckPath n).symm p).2)
    (fun p₁ _ p₂ _ h ↦ (markedTreeEquivSkewDyckPath n).symm.injective (Subtype.ext h))
    fun t ht ↦ ⟨markedTreeEquivSkewDyckPath n ⟨t, mem_markedTreesOfNumNodesEq.mp ht⟩,
      Finset.mem_univ _, by simp⟩

/-- Verification that there are `10` skew Dyck paths of semilength `3` (`6` steps), matching the
`10` diagrams of Section 4. -/
theorem card_skewDyckPath_three : Fintype.card (SkewDyckPath 3) = 10 := by
  rw [card_skewDyckPath, markedTreeCount_values.2.2.2.2.1]

/-! ### Unified six-way OEIS A002212 combinatorial equivalences (Section 6, line 1408) -/

/-- Explicit bijection between Hex-trees with `n` nodes and marked ordered trees with `n + 1`
nodes. -/
def hexTreeEquivMarkedTree (n : ℕ) :
    {h : HexTree // HexTree.numNodes h = n} ≃ {t : MarkedOrderedTree // t.numNodes = n + 1} where
  toFun x :=
    ⟨markedOrderedTreeEquivUnaryBinary.symm (hexTreeEquivUnaryBinary x.1), by
      rw [numNodes_markedOrderedTreeEquivUnaryBinary_symm, numNodes_hexTreeEquivUnaryBinary, x.2]⟩
  invFun y :=
    ⟨hexTreeEquivUnaryBinary.symm (markedOrderedTreeEquivUnaryBinary y.1), by
      have h1 := numNodes_hexTreeEquivUnaryBinary
        (hexTreeEquivUnaryBinary.symm (markedOrderedTreeEquivUnaryBinary y.1))
      rw [hexTreeEquivUnaryBinary.apply_symm_apply] at h1
      have h2 := numNodes_markedOrderedTreeEquivUnaryBinary y.1
      omega⟩
  left_inv x := by ext1; simp
  right_inv y := by ext1; simp

/-- Explicit bijection between skew Dyck paths of semilength `n + 1` and `3`-coloured Motzkin paths
of length `n`, composing contour-walk, unary-binary, rotation, and 3-Motzkin equivalences. -/
def skewDyckPathEquivThreeMotzkin (n : ℕ) :
    SkewDyckPath (n + 1) ≃ ColoredMotzkinPath 3 n :=
  ((markedTreeEquivSkewDyckPath (n + 1)).symm.trans
    (Equiv.subtypeEquiv markedOrderedTreeEquivUnaryBinary fun t ↦ by
      have := numNodes_markedOrderedTreeEquivUnaryBinary t; omega)).trans
    ((multiEdgeTreeEquivUnaryBinaryOfSize (n + 1)).symm.trans
      (multiEdgeTreeEquivThreeMotzkin n))

/-- Six-way OEIS A002212 enumeration theorem: for every `n : ℕ`, uncoloured unary-binary trees of
size `n + 1`, Hex-trees of size `n + 1`, marked ordered trees of size `n + 2`, skew Dyck paths of
semilength `n + 1`, multi-edge plane trees with `n + 1` total edges, and `3`-coloured Motzkin paths
of length `n` all have the same cardinality `unaryBinaryCount 1 (n + 1)`. -/
theorem oeisA002212_six_counts_eq (n : ℕ) :
    hexTreeCount (n + 1) = unaryBinaryCount 1 (n + 1) ∧
    markedTreeCount (n + 2) = unaryBinaryCount 1 (n + 1) ∧
    Fintype.card (SkewDyckPath (n + 1)) = unaryBinaryCount 1 (n + 1) ∧
    multiEdgeTreeCount (n + 1) = unaryBinaryCount 1 (n + 1) ∧
    threeMotzkinCount n = unaryBinaryCount 1 (n + 1) :=
  ⟨hexTreeCount_eq_unaryBinaryCount_one (n + 1),
    markedTreeCount_succ (n + 1),
    (card_skewDyckPath (n + 1)).trans (markedTreeCount_succ (n + 1)),
    multiEdgeTreeCount_eq_unaryBinaryCount_one (n + 1),
    (threeMotzkinCount_eq_multiEdgeTreeCount_succ n).trans
      (multiEdgeTreeCount_eq_unaryBinaryCount_one (n + 1))⟩

end Papers.arxiv_2106_14782
