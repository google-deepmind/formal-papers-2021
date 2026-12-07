module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minori Okamura, Keiichi Sakai, "Span of the
   Jones polynomials of certain v-adequate virtual links", arXiv:2101.05999,
   https://arxiv.org/abs/2101.05999, DOI: https://doi.org/10.1142/S0218216521500012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.Region.Basic
public import Papers.arxiv_2101_05999.BracketAndSpan

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The Twisted Fat Frame and Turaev Surface of a Virtual Link Diagram

Formalization of Section 2.2 (`2-2_Turaev.tex`) and Theorem `\ref{Atom_ThAtomProperSpan}` of
Section 4.1 (`4-1_spanAdequate.tex`, lines 14–26 and 211–223) from Okamura–Sakai
(`arXiv:2101.05999v2`), under standard Lean axioms.

## Mathematical model

Around the $n$ real crossings of `D : TauCeti.PDCode n`, the **twisted fat frame** $F(D)$ is
encoded canonically as the ribbon/cellular surface (`TuraevFlag D := Fin (4 * n) × Bool`) equipped
with the three fixed-point-free involutions:
* `turaevFlagV0`: crossing-edge involution `(h, s) ↦ (h, !s)`,
* `turaevFlagV1`: vertex-corner involution around each crossing disk,
* `turaevFlagE`: band-edge involution along `D.edgePair.val`, which preserves orientation on
  alternating arcs (`D.halfEdgeIsOver h ≠ D.halfEdgeIsOver (D.edgePair.val h)`) and inserts a
  half-twist on non-alternating arcs (`D.halfEdgeIsOver h = D.halfEdgeIsOver (D.edgePair.val h)`).

The orbits of `⟨turaevFlagV0, turaevFlagV1⟩` correspond bijectively to the `n` crossings (0-cells),
the orbits of `⟨turaevFlagV0, turaevFlagE⟩` correspond bijectively to the `2 * n` diagram arcs
(1-cells), and the boundary cycles `⟨turaevFlagV1, turaevFlagE⟩` (with `2 * c₀` spherical caps for
the `c₀` crossingless components) correspond bijectively to
`D.CrossingCircle (fun _ ↦ true) ⊕ D.CrossingCircle (fun _ ↦ false)` (Remark
`\ref{Atom2_LemLoopsAsB}`).

## Main declarations

* `Papers.«arxiv-2101.05999».TuraevFlag`, `turaevFlagV0`, `turaevFlagV1`, `turaevFlagE`,
  `TuraevVertex`, `TuraevEdge`, `turaevVertexEquiv`, `turaevEdgeEquiv`, `turaevBoundaryEquiv`:
  the combinatorial twisted fat frame $F(D)$, its cellular 0-cells and 1-cells, and the bijection
  between its boundary components and the `s_A` and `s_B` circles (`\label{Atom2_LemLoopsAsB}`).
* `Papers.«arxiv-2101.05999».turaevEulerChar`,
  `Papers.«arxiv-2101.05999».allALoopCount_add_allBLoopCount_eq`: Lemma `\ref{Atom_LemEulercha}`
  ($\sharp D(s_A) + \sharp D(s_B) = \chi(D) + c(D)$).
* `Papers.«arxiv-2101.05999».isAdequate_iff_four_turaevBoundaryCircle_distinct`: Remark 3.2
  (`3_VAdequate.tex`) characterizing adequacy by distinctness of the four boundary circles of
  $\partial F(D)$ meeting the four corners of each real crossing.
* `Papers.«arxiv-2101.05999».IsOrientableTuraev`, `IsAlternating.isOrientableTuraev`,
  `exists_face_twoColoring_of_isPlanar`, `IsPlanar.isOrientableTuraev`: orientability of $T_D$
  for alternating and planar (`\cite{Turaev87}`) diagrams, and unorientable virtual witnesses.
* `Papers.«arxiv-2101.05999».kauffmanSpread_le_turaevBound`,
  `Papers.«arxiv-2101.05999».VirtualEquiv.kauffmanSpread_le_turaevBound`: Theorem
  `\ref{Atom_ThAtomProperSpan}` ($\Span(L) \le 4 c(D) + 2(\chi(D) - 2)$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_05999

open Equiv Equiv.Perm Finset TauCeti TauCeti.PDCode

/-! ### Combinatorial twisted fat frame $F(D)$ and Remark `\ref{Atom2_LemLoopsAsB}` -/

section TuraevComplex

variable {n : ℕ}

/-- Flags of the cellular decomposition of the twisted fat frame $F(D)$ around the `n` real
crossings: each half-edge `h` carries two local sides `s : Bool` (`true` for the corner from `h`
to `D.crossingRotation h`, `false` for the corner from `D.crossingRotation⁻¹ h` to `h`). -/
abbrev TuraevFlag (n : ℕ) : Type := Fin (4 * n) × Bool

/-- Checkerboard boundary color of a flag `(h, s)` around its crossing disk: `false` (red) for an
`A`-splice corner and `true` (blue) for a `B`-splice corner. -/
def turaevFlagColor (D : PDCode n) (f : TuraevFlag n) : Bool :=
  bif f.2 then D.halfEdgeIsOver f.1 else !D.halfEdgeIsOver f.1

/-- Transversal flip across a half-edge (`v₀`): exchanges the two sides of `h`. -/
def turaevFlagV0 (f : TuraevFlag n) : TuraevFlag n :=
  (f.1, !f.2)

/-- Vertex-corner involution (`v₁`): walks inside the crossing disk across one corner. -/
def turaevFlagV1 (D : PDCode n) (f : TuraevFlag n) : TuraevFlag n :=
  if f.2 then (D.crossingRotation f.1, false) else (D.crossingRotation⁻¹ f.1, true)

/-- Twisted-band involution (`e`): walks along `D.edgePair.val` on the twisted fat frame `F(D)`,
preserving orientation on alternating arcs (`halfEdgeIsOver h ≠ halfEdgeIsOver (ep h)`) and
inserting a half-twist on non-alternating arcs (`halfEdgeIsOver h = halfEdgeIsOver (ep h)`). -/
def turaevFlagE (D : PDCode n) (f : TuraevFlag n) : TuraevFlag n :=
  (D.edgePair.val f.1,
    if D.halfEdgeIsOver f.1 == D.halfEdgeIsOver (D.edgePair.val f.1) then f.2 else !f.2)

@[simp]
theorem turaevFlagV0_involutive (f : TuraevFlag n) : turaevFlagV0 (turaevFlagV0 f) = f := by
  cases f
  simp [turaevFlagV0]

@[simp]
theorem turaevFlagV1_involutive (D : PDCode n) (f : TuraevFlag n) :
    turaevFlagV1 D (turaevFlagV1 D f) = f := by
  rcases f with ⟨h, _ | _⟩ <;> simp [turaevFlagV1]

@[simp]
theorem turaevFlagE_involutive (D : PDCode n) (f : TuraevFlag n) :
    turaevFlagE D (turaevFlagE D f) = f := by
  rcases f with ⟨h, s⟩
  dsimp [turaevFlagE]
  rw [D.edgePair.apply_apply h]
  by_cases heq : (D.halfEdgeIsOver h == D.halfEdgeIsOver (D.edgePair.val h)) = true
  · have h1 : D.halfEdgeIsOver h = D.halfEdgeIsOver (D.edgePair.val h) := beq_iff_eq.mp heq
    have h2 : (D.halfEdgeIsOver (D.edgePair.val h) == D.halfEdgeIsOver h) = true :=
      beq_iff_eq.mpr h1.symm
    simp [heq, h2]
  · have h1 : D.halfEdgeIsOver h ≠ D.halfEdgeIsOver (D.edgePair.val h) := by
      intro hEq
      exact heq (beq_iff_eq.mpr hEq)
    have h2 : (D.halfEdgeIsOver (D.edgePair.val h) == D.halfEdgeIsOver h) = false :=
      beq_false_of_ne h1.symm
    simp [heq, h2]

theorem turaevFlagV0_ne (f : TuraevFlag n) : turaevFlagV0 f ≠ f := by
  rcases f with ⟨h, _ | _⟩ <;> simp [turaevFlagV0]

theorem turaevFlagE_ne (D : PDCode n) (f : TuraevFlag n) : turaevFlagE D f ≠ f := by
  intro h
  have h1 := congrArg Prod.fst h
  exact D.edgePair.apply_ne f.1 h1

@[simp]
theorem turaevFlagColor_v0 (D : PDCode n) (f : TuraevFlag n) :
    turaevFlagColor D (turaevFlagV0 f) = !turaevFlagColor D f := by
  rcases f with ⟨h, _ | _⟩ <;> simp [turaevFlagColor, turaevFlagV0]

@[simp]
theorem turaevFlagColor_v1 (D : PDCode n) (f : TuraevFlag n) :
    turaevFlagColor D (turaevFlagV1 D f) = turaevFlagColor D f := by
  rcases f with ⟨h, _ | _⟩
  · have hrot : D.halfEdgeIsOver (D.crossingRotation.symm h) = !D.halfEdgeIsOver h := by
      have h0 := D.halfEdgeIsOver_crossingRotation (D.crossingRotation.symm h)
      rw [D.crossingRotation.apply_symm_apply] at h0
      cases h1 : D.halfEdgeIsOver h <;> cases h2 : D.halfEdgeIsOver (D.crossingRotation.symm h) <;>
        simp_all
    simp [turaevFlagColor, turaevFlagV1, Equiv.Perm.inv_def, hrot]
  · simp [turaevFlagColor, turaevFlagV1]

@[simp]
theorem turaevFlagColor_e (D : PDCode n) (f : TuraevFlag n) :
    turaevFlagColor D (turaevFlagE D f) = turaevFlagColor D f := by
  rcases f with ⟨h, s⟩
  dsimp [turaevFlagColor, turaevFlagE]
  cases s <;> cases ha : D.halfEdgeIsOver h <;> cases hb : D.halfEdgeIsOver (D.edgePair.val h) <;>
    simp

/-- The step relation generating the boundary circles (`⟨turaevFlagV1, turaevFlagE⟩`) of the
twisted fat frame $F(D)$. -/
def TuraevBoundaryStep (D : PDCode n) (f g : TuraevFlag n) : Prop :=
  g = turaevFlagV1 D f ∨ g = turaevFlagE D f

/-- The boundary components of the twisted fat frame $F(D)$ (`\partial F(D)`). -/
abbrev TuraevBoundaryCircle (D : PDCode n) : Type :=
  Quotient (Relation.EqvGen.setoid (TuraevBoundaryStep D))

private theorem exists_crossing_of_halfEdge (D : PDCode n) (h : Fin (4 * n)) :
    ∃ (i : Fin n) (k : Fin 4), D.crossing i k = h := by
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
  exact ⟨i, k, D.crossing_apply i k⟩

private theorem crossingRotation_inv_crossing (D : PDCode n) (i : Fin n) (k : Fin 4) :
    D.crossingRotation⁻¹ (D.crossing i k) = D.crossing i (k - 1) := by
  rw [Perm.inv_eq_iff_eq]
  simp [sub_add_cancel]

private theorem turaevFlagV1_fst_eq_smoothingTurn (D : PDCode n) (f : TuraevFlag n) :
    (turaevFlagV1 D f).1 =
      D.smoothingTurn (D.smoothingChoice (fun _ ↦ !turaevFlagColor D f)) f.1 := by
  rcases f with ⟨h, s⟩
  obtain ⟨i, k, rfl⟩ := exists_crossing_of_halfEdge D h
  have hturn (c : Bool) : D.smoothingTurn (D.smoothingChoice (fun _ ↦ c)) (D.crossing i k) =
      D.crossing i (slotSmoothing (D.smoothingChoice (fun _ ↦ c) i) k) := by
    simp [PDCode.crossing_apply]
  have hs_ch (c : Bool) :
      D.smoothingChoice (fun _ ↦ c) i = (bif c then D.overPair i else !D.overPair i) := by
    cases c <;> simp
  cases s
  · dsimp [turaevFlagV1]
    change D.crossingRotation⁻¹ (D.crossing i k) = _
    rw [crossingRotation_inv_crossing, hturn, hs_ch]
    dsimp [turaevFlagColor]
    rw [D.halfEdgeIsOver_crossing, D.isOver_def]
    congr 1
    cases D.overPair i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_sub, sub_self,
        Fin.reduceSub, zero_ne_one, Fin.reduceEq, or_self, or_false, or_true, decide_false,
        decide_true, BEq.rfl, beq_true, beq_false, Bool.not_true, Bool.not_false, cond_eq_ite,
        Bool.false_eq_true, ↓reduceIte, slotSmoothing_true, slotSmoothing_false, Perm.coe_mul,
        Function.comp_apply, swap_apply_right] <;>
      decide
  · dsimp [turaevFlagV1]
    have hcr : D.crossingRotation (D.crossing i k) = D.crossing i (k + 1) := by
      rw [D.crossing_apply]
      exact D.crossingRotation_crossing i k
    rw [hcr, hturn, hs_ch]
    dsimp [turaevFlagColor]
    rw [D.halfEdgeIsOver_crossing, D.isOver_def]
    congr 1
    cases D.overPair i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add, Fin.reduceAdd,
        zero_ne_one, Fin.reduceEq, or_self, or_false, or_true, decide_false, decide_true, BEq.rfl,
        beq_true, beq_false, Bool.not_true, Bool.not_false, cond_eq_ite, Bool.false_eq_true,
        ↓reduceIte, slotSmoothing_true, slotSmoothing_false, Perm.coe_mul, Function.comp_apply,
        swap_apply_left] <;>
      decide

private theorem flagColor_eq_iff_snd (D : PDCode n) (h : Fin (4 * n)) (s c : Bool) :
    turaevFlagColor D (h, s) = c ↔ s = if c then D.halfEdgeIsOver h else !D.halfEdgeIsOver h := by
  cases s <;> cases c <;> cases ha : D.halfEdgeIsOver h <;> simp [turaevFlagColor, ha]

private def turaevBoundaryToSum (D : PDCode n) :
    TuraevFlag n → D.CrossingCircle (fun _ ↦ true) ⊕ D.CrossingCircle (fun _ ↦ false) :=
  fun f ↦ if turaevFlagColor D f then .inr ⟦f.1⟧ else .inl ⟦f.1⟧

private theorem turaevBoundaryToSum_invariant (D : PDCode n) {f g : TuraevFlag n}
    (h : TuraevBoundaryStep D f g) :
    turaevBoundaryToSum D f = turaevBoundaryToSum D g := by
  rcases h with rfl | rfl
  · dsimp [turaevBoundaryToSum]
    rw [turaevFlagColor_v1, turaevFlagV1_fst_eq_smoothingTurn]
    cases hc : turaevFlagColor D f <;> simp [CrossingCircle.mk_smoothingTurn]
  · dsimp [turaevBoundaryToSum]
    rw [turaevFlagColor_e]
    change (if turaevFlagColor D f then Sum.inr ⟦f.1⟧ else Sum.inl ⟦f.1⟧) =
      if turaevFlagColor D f then Sum.inr ⟦D.edgePair.val f.1⟧ else Sum.inl ⟦D.edgePair.val f.1⟧
    cases turaevFlagColor D f <;> simp [CrossingCircle.mk_edgePair]

/-- Bijection between the boundary components of the twisted fat frame $\partial F(D)$ and the
crossing-bearing circles of `D(s_A)` and `D(s_B)`. -/
def turaevBoundaryEquiv (D : PDCode n) :
    TuraevBoundaryCircle D ≃
      D.CrossingCircle (fun _ ↦ true) ⊕ D.CrossingCircle (fun _ ↦ false) where
  toFun := Quotient.lift (turaevBoundaryToSum D) fun _ _ h ↦ by
    induction h with
    | rel _ _ hr => exact turaevBoundaryToSum_invariant D hr
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  invFun := Sum.elim
    (Quotient.lift (fun h ↦ Quotient.mk _ (h, !D.halfEdgeIsOver h)) fun _ _ hab ↦ by
      induction hab with
      | rel x y hxy =>
          refine Quotient.sound (Relation.EqvGen.rel _ _ ?_)
          rcases hxy with rfl | rfl
          · right
            ext
            · simp [turaevFlagE]
            · dsimp [turaevFlagE]
              cases D.halfEdgeIsOver x <;> cases D.halfEdgeIsOver (D.edgePair.val x) <;>
                simp
          · left
            have hc : turaevFlagColor D (x, !D.halfEdgeIsOver x) = false := by
              rw [flagColor_eq_iff_snd]
              simp
            have hf := turaevFlagV1_fst_eq_smoothingTurn D (x, !D.halfEdgeIsOver x)
            rw [hc] at hf
            have hsnd : (turaevFlagV1 D (x, !D.halfEdgeIsOver x)).2 =
                !D.halfEdgeIsOver (D.smoothingTurn (D.smoothingChoice (fun _ ↦ true)) x) := by
              have hcol := turaevFlagColor_v1 D (x, !D.halfEdgeIsOver x)
              rw [hc] at hcol
              have hiff := (flagColor_eq_iff_snd D (turaevFlagV1 D (x, !D.halfEdgeIsOver x)).1
                (turaevFlagV1 D (x, !D.halfEdgeIsOver x)).2 false).mp hcol
              simpa [hf] using hiff
            exact Prod.ext hf.symm hsnd.symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
    (Quotient.lift (fun h ↦ Quotient.mk _ (h, D.halfEdgeIsOver h)) fun _ _ hab ↦ by
      induction hab with
      | rel x y hxy =>
          refine Quotient.sound (Relation.EqvGen.rel _ _ ?_)
          rcases hxy with rfl | rfl
          · right
            ext
            · simp [turaevFlagE]
            · dsimp [turaevFlagE]
              cases D.halfEdgeIsOver x <;> cases D.halfEdgeIsOver (D.edgePair.val x) <;>
                simp
          · left
            have hc : turaevFlagColor D (x, D.halfEdgeIsOver x) = true := by
              rw [flagColor_eq_iff_snd]
              simp
            have hf := turaevFlagV1_fst_eq_smoothingTurn D (x, D.halfEdgeIsOver x)
            rw [hc] at hf
            have hsnd : (turaevFlagV1 D (x, D.halfEdgeIsOver x)).2 =
                D.halfEdgeIsOver (D.smoothingTurn (D.smoothingChoice (fun _ ↦ false)) x) := by
              have hcol := turaevFlagColor_v1 D (x, D.halfEdgeIsOver x)
              rw [hc] at hcol
              have hiff := (flagColor_eq_iff_snd D (turaevFlagV1 D (x, D.halfEdgeIsOver x)).1
                (turaevFlagV1 D (x, D.halfEdgeIsOver x)).2 true).mp hcol
              simpa [hf] using hiff
            exact Prod.ext hf.symm hsnd.symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
  left_inv q := by
    induction q using Quotient.ind with | _ f
    rcases f with ⟨h, s⟩
    change _ = (Quotient.mk _ (h, s) : TuraevBoundaryCircle D)
    cases hc : turaevFlagColor D (h, s)
    · have hs : s = !D.halfEdgeIsOver h := by
        simpa using (flagColor_eq_iff_snd D h s false).mp hc
      subst hs
      simp [turaevBoundaryToSum, hc]
    · have hs : s = D.halfEdgeIsOver h := by
        simpa using (flagColor_eq_iff_snd D h s true).mp hc
      subst hs
      simp [turaevBoundaryToSum, hc]
  right_inv x := by
    rcases x with c | c <;>
    · induction c using Quotient.ind with | _ h
      cases hover : D.halfEdgeIsOver h <;>
      · simp [turaevBoundaryToSum, turaevFlagColor, hover]

/-- Number of crossing-bearing boundary components of $F(D)$, matching the cellular 2-cells over
the crossing components: `(D.allALoopCount - c₀) + (D.allBLoopCount - c₀)`. -/
theorem card_turaevBoundaryCircle (D : PDCode n) :
    Nat.card (TuraevBoundaryCircle D) =
      (D.allALoopCount - D.crossinglessComponentCount) +
        (D.allBLoopCount - D.crossinglessComponentCount) := by
  have hA := D.card_resolvedCircle (fun _ ↦ true)
  have hB := D.card_resolvedCircle (fun _ ↦ false)
  rw [Fintype.card_sum, Fintype.card_fin] at hA hB
  rw [Nat.card_congr (turaevBoundaryEquiv D), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, PDCode.allALoopCount_def, PDCode.allBLoopCount_def]
  omega

private def halfEdgeVertex (D : PDCode n) (h : Fin (4 * n)) : Fin n :=
  ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).1

private theorem halfEdgeVertex_crossing (D : PDCode n) (i : Fin n) (k : Fin 4) :
    halfEdgeVertex D (D.crossing i k) = i := by
  simp [halfEdgeVertex, PDCode.crossing_apply]

private theorem halfEdgeVertex_crossingRotation (D : PDCode n) (h : Fin (4 * n)) :
    halfEdgeVertex D (D.crossingRotation h) = halfEdgeVertex D h := by
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
  rw [D.crossingRotation_crossing, ← D.crossing_apply, halfEdgeVertex_crossing,
    halfEdgeVertex_crossing]

private theorem halfEdgeVertex_turaevFlagV1 (D : PDCode n) (f : TuraevFlag n) :
    halfEdgeVertex D (turaevFlagV1 D f).1 = halfEdgeVertex D f.1 := by
  rcases f with ⟨h, _ | _⟩
  · dsimp [turaevFlagV1]
    have h0 := halfEdgeVertex_crossingRotation D (D.crossingRotation⁻¹ h)
    rw [Equiv.Perm.inv_def, D.crossingRotation.apply_symm_apply] at h0
    exact h0.symm
  · dsimp [turaevFlagV1]
    exact halfEdgeVertex_crossingRotation D h

private theorem turaevFlagV1_crossing_true (D : PDCode n) (i : Fin n) (k : Fin 4) :
    turaevFlagV1 D (D.crossing i k, true) = (D.crossing i (k + 1), false) := by
  dsimp [turaevFlagV1]
  rw [D.crossing_apply, D.crossingRotation_crossing]

/-- The step relation generating the cellular 0-cells (`⟨turaevFlagV0, turaevFlagV1⟩`, crossing
disks) of the twisted fat frame $F(D)$. -/
def TuraevVertexStep (D : PDCode n) (f g : TuraevFlag n) : Prop :=
  g = turaevFlagV0 f ∨ g = turaevFlagV1 D f

/-- The cellular 0-cells (crossing disks) of the Turaev surface $T_D$. -/
abbrev TuraevVertex (D : PDCode n) : Type :=
  Quotient (Relation.EqvGen.setoid (TuraevVertexStep D))

/-- Bijection between the cellular 0-cells `TuraevVertex D` of $T_D$ and the `n` crossings
`Fin n`. -/
def turaevVertexEquiv (D : PDCode n) : TuraevVertex D ≃ Fin n where
  toFun := Quotient.lift (fun f ↦ halfEdgeVertex D f.1) fun _ _ h ↦ by
    induction h with
    | rel _ _ hr =>
        rcases hr with rfl | rfl
        · rfl
        · exact (halfEdgeVertex_turaevFlagV1 D _).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  invFun i := Quotient.mk _ (D.crossing i 0, true)
  left_inv q := by
    induction q using Quotient.ind with | _ f
    rcases f with ⟨h, s⟩
    obtain ⟨i, k, rfl⟩ := exists_crossing_of_halfEdge D h
    change (Quotient.mk _ (D.crossing (halfEdgeVertex D (D.crossing i k)) 0, true) :
      TuraevVertex D) = Quotient.mk _ (D.crossing i k, s)
    rw [halfEdgeVertex_crossing]
    have htrue : ∀ m : ℕ, Relation.EqvGen (TuraevVertexStep D)
        (D.crossing i 0, true) (D.crossing i (Fin.ofNat 4 m), true) := by
      intro m
      induction m with
      | zero => exact Relation.EqvGen.refl _
      | succ m ih =>
          have hv1 : TuraevVertexStep D
              (D.crossing i (Fin.ofNat 4 m), true)
              (D.crossing i (Fin.ofNat 4 m + 1), false) :=
            .inr (turaevFlagV1_crossing_true D i _).symm
          have hv0 : TuraevVertexStep D
              (D.crossing i (Fin.ofNat 4 m + 1), false)
              (D.crossing i (Fin.ofNat 4 m + 1), true) :=
            .inl rfl
          have hfin : (Fin.ofNat 4 m + 1 : Fin 4) = Fin.ofNat 4 (m + 1) :=
            Fin.ext (by simp [Fin.ofNat_eq_cast, Fin.val_add, Nat.add_mod])
          rw [hfin] at hv1 hv0
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hv1))
            (Relation.EqvGen.rel _ _ hv0)
    have hk : Relation.EqvGen (TuraevVertexStep D)
        (D.crossing i 0, true) (D.crossing i k, true) := by
      simpa [Fin.ofNat_eq_cast] using htrue k.val
    cases s
    · exact Quotient.sound
        (Relation.EqvGen.trans _ _ _ hk (Relation.EqvGen.rel _ _ (.inl rfl)))
    · exact Quotient.sound hk
  right_inv i := halfEdgeVertex_crossing D i 0

/-- Number of cellular 0-cells (crossings) of the Turaev surface $T_D$: `n`. -/
theorem card_turaevVertex (D : PDCode n) : Nat.card (TuraevVertex D) = n := by
  rw [Nat.card_congr (turaevVertexEquiv D), Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem edgePair_sameCycle_iff (D : PDCode n) {x y : Fin (4 * n)} :
    D.edgePair.val.SameCycle x y ↔ y = x ∨ y = D.edgePair.val x := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpow (m : ℕ) : (D.edgePair.val ^ m) x = x ∨ (D.edgePair.val ^ m) x = D.edgePair.val x := by
      induction m with
      | zero => exact .inl rfl
      | succ m ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h | h
          · exact .inr (congrArg _ h)
          · exact .inl (by rw [h, D.edgePair.apply_apply])
    have hinv : D.edgePair.val⁻¹ = D.edgePair.val :=
      inv_eq_of_mul_eq_one_right (Equiv.ext D.edgePair.apply_apply)
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk, zpow_natCast]
      exact hpow k.natAbs
    · rw [hk, zpow_neg, ← inv_zpow, hinv, zpow_natCast]
      exact hpow k.natAbs
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.mpr (SameCycle.refl _ _)

/-- The step relation generating the cellular 1-cells (`⟨turaevFlagV0, turaevFlagE⟩`, diagram
arcs) of the twisted fat frame $F(D)$. -/
def TuraevEdgeStep (D : PDCode n) (f g : TuraevFlag n) : Prop :=
  g = turaevFlagV0 f ∨ g = turaevFlagE D f

/-- The cellular 1-cells (diagram arcs) of the Turaev surface $T_D$. -/
abbrev TuraevEdge (D : PDCode n) : Type :=
  Quotient (Relation.EqvGen.setoid (TuraevEdgeStep D))

private theorem eqvGen_turaevEdgeStep_edgePair (D : PDCode n) (x : Fin (4 * n)) :
    Relation.EqvGen (TuraevEdgeStep D) (x, true) (D.edgePair.val x, true) := by
  by_cases hov : D.halfEdgeIsOver x = D.halfEdgeIsOver (D.edgePair.val x)
  · refine Relation.EqvGen.rel _ _ (.inr ?_)
    simp [turaevFlagE, hov]
  · have he : TuraevEdgeStep D (x, true) (D.edgePair.val x, false) := by
      refine .inr ?_
      simp [turaevFlagE, hov]
    have hv0 : TuraevEdgeStep D (D.edgePair.val x, false) (D.edgePair.val x, true) :=
      .inl rfl
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ he) (Relation.EqvGen.rel _ _ hv0)

/-- Bijection between the cellular 1-cells `TuraevEdge D` of $T_D$ and the `2 * n` diagram
arcs `Quotient (SameCycle.setoid D.edgePair.val)`. -/
def turaevEdgeEquiv (D : PDCode n) :
    TuraevEdge D ≃ Quotient (SameCycle.setoid D.edgePair.val) where
  toFun := Quotient.lift (fun f ↦ Quotient.mk (SameCycle.setoid D.edgePair.val) f.1)
    fun _ _ h ↦ by
      induction h with
      | rel _ _ hr =>
          rcases hr with rfl | rfl
          · rfl
          · exact Quotient.sound (sameCycle_apply_right.mpr (SameCycle.refl _ _))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  invFun := Quotient.lift (fun h ↦ Quotient.mk _ (h, true)) fun x _ hab ↦ by
    rcases (edgePair_sameCycle_iff D).mp hab with rfl | rfl
    · rfl
    · exact Quotient.sound (eqvGen_turaevEdgeStep_edgePair D x)
  left_inv q := by
    induction q using Quotient.ind with | _ f
    rcases f with ⟨h, _ | _⟩
    · exact Quotient.sound (Relation.EqvGen.rel _ _ (.inl rfl))
    · rfl
  right_inv q := by
    induction q using Quotient.ind with | _ h
    rfl

/-- Number of cellular 1-cells (diagram arcs) of the Turaev surface $T_D$: `2 * n`. -/
theorem card_turaevEdge (D : PDCode n) : Nat.card (TuraevEdge D) = 2 * n := by
  rw [Nat.card_congr (turaevEdgeEquiv D), ← orbitCount_def, D.orbitCount_edgePair]

/-- **Combinatorial Euler characteristic of the Turaev surface $T_D$**: cellularly, $T_D$ has
`Nat.card (TuraevVertex D) = n` 0-cells (crossings), `Nat.card (TuraevEdge D) = 2 * n` 1-cells
(arcs), `Nat.card (TuraevBoundaryCircle D)` 2-cells (disks attached along $\partial F(D)$), and
`c₀` disjoint spheres $S^2$ (Euler characteristic `2` each) for the `c₀` crossingless components,
giving
$\chi(D) = V - E + F + 2 c_0 = \sharp D(s_A) + \sharp D(s_B) - c(D)$. -/
noncomputable def turaevEulerChar (D : PDCode n) : ℤ :=
  (Nat.card (TuraevVertex D) : ℤ) - (Nat.card (TuraevEdge D) : ℤ) +
    (Nat.card (TuraevBoundaryCircle D) : ℤ) + 2 * (D.crossinglessComponentCount : ℤ)

/-- Definitional cellular equality for `turaevEulerChar` ($V - E + F + 2 c_0$). -/
theorem turaevEulerChar_def (D : PDCode n) :
    turaevEulerChar D =
      (Nat.card (TuraevVertex D) : ℤ) - (Nat.card (TuraevEdge D) : ℤ) +
        (Nat.card (TuraevBoundaryCircle D) : ℤ) + 2 * (D.crossinglessComponentCount : ℤ) :=
  (rfl)

/-- Cellular vertex-edge-face form of `turaevEulerChar` with explicit crossing and arc counts
`n - 2 * n + |∂F(D)| + 2 * c₀`. -/
theorem turaevEulerChar_eq_cellular (D : PDCode n) :
    turaevEulerChar D =
      (n : ℤ) - 2 * n + (Nat.card (TuraevBoundaryCircle D) : ℤ) +
        2 * D.crossinglessComponentCount := by
  rw [turaevEulerChar_def, card_turaevVertex, card_turaevEdge, Nat.cast_mul, Nat.cast_ofNat]

/-- State-circle formula for the Turaev Euler characteristic:
$\chi(D) = \sharp D(s_A) + \sharp D(s_B) - c(D)$. -/
theorem turaevEulerChar_eq (D : PDCode n) :
    turaevEulerChar D = (D.allALoopCount : ℤ) + (D.allBLoopCount : ℤ) - n := by
  have hA : D.crossinglessComponentCount ≤ D.allALoopCount := by
    rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def]
    exact Nat.le_add_left _ _
  have hB : D.crossinglessComponentCount ≤ D.allBLoopCount := by
    rw [PDCode.allBLoopCount_def, PDCode.stateLoopCount_def]
    exact Nat.le_add_left _ _
  rw [turaevEulerChar_eq_cellular, card_turaevBoundaryCircle]
  omega

/-- Euler characteristic identity for the Turaev surface:
$\sharp D(s_A) + \sharp D(s_B) = \chi(D) + c(D)$. -/
theorem allALoopCount_add_allBLoopCount_eq (D : PDCode n) :
    (D.allALoopCount : ℤ) + (D.allBLoopCount : ℤ) = turaevEulerChar D + n := by
  rw [turaevEulerChar_eq]
  ring

/-- For a crossingless diagram with `c₀` trivial circles, $T_D$ is a union of `c₀` spheres $S^2$
with $\chi(D) = 2 c_0$. -/
theorem turaevEulerChar_of_zero (D : PDCode 0) :
    turaevEulerChar D = 2 * D.crossinglessComponentCount := by
  simp [turaevEulerChar_eq, PDCode.allALoopCount_def, PDCode.allBLoopCount_def]
  ring

@[simp]
theorem turaevEulerChar_mirror (D : PDCode n) :
    turaevEulerChar D.mirror = turaevEulerChar D := by
  simp [turaevEulerChar_eq, add_comm]

@[simp]
theorem turaevEulerChar_relabel {m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    turaevEulerChar (D.relabel half cross) = turaevEulerChar D := by
  have hnm : n = m := by simpa using Fintype.card_congr cross
  simp [turaevEulerChar_eq, hnm]

@[simp]
theorem turaevEulerChar_rotateCrossing (D : PDCode n) (i : Fin n) :
    turaevEulerChar (D.rotateCrossing i) = turaevEulerChar D := by
  simp [turaevEulerChar_eq]

/-- Refined Kauffman–Murasugi–Thistlethwaite spread bound via the Turaev Euler characteristic:
$\mathrm{span}\langle D \rangle \le 4 c(D) + 2(\chi(D) - 2)$. -/
theorem kauffmanSpread_le_turaevBound {D : PDCode n} (hc : 0 < D.componentCount) :
    (D.kauffmanSpread : ℤ) ≤ 4 * (n : ℤ) + 2 * (turaevEulerChar D - 2) := by
  have hsp := PDCode.kauffmanSpread_le_of_componentCount_pos hc
  have hA : 1 ≤ D.allALoopCount := by
    rw [PDCode.allALoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  have hB : 1 ≤ D.allBLoopCount := by
    rw [PDCode.allBLoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  have heu := allALoopCount_add_allBLoopCount_eq D
  omega

/-- For an oriented link diagram with `0 < D.toPDCode.componentCount`, the Jones $T$-spread bound
reads `2 * D.jonesSpread ≤ 4 * n + 2 * (turaevEulerChar D.toPDCode - 2)`. -/
theorem jonesSpread_le_turaevBound {D : OrientedPDCode n} (hc : 0 < D.toPDCode.componentCount) :
    2 * (D.jonesSpread : ℤ) ≤ 4 * (n : ℤ) + 2 * (turaevEulerChar D.toPDCode - 2) := by
  have h := kauffmanSpread_le_turaevBound hc
  rwa [OrientedPDCode.kauffmanSpread_toPDCode, Nat.cast_mul, Nat.cast_ofNat] at h

/-- Refined KMT inequality for any diagram equivalent to `D` (`4-1_spanAdequate.tex`,
Theorem `\ref{Atom_ThAtomProperSpan}`). -/
theorem VirtualEquiv.kauffmanSpread_le_turaevBound {m : ℕ} {D₀ : PDCode m} {D : PDCode n}
    (hEq : VirtualEquiv D₀ D) (hc : 0 < D.componentCount) :
    (D₀.kauffmanSpread : ℤ) ≤ 4 * (n : ℤ) + 2 * (turaevEulerChar D - 2) := by
  rw [hEq.kauffmanSpread_eq]
  exact Papers.arxiv_2101_05999.kauffmanSpread_le_turaevBound hc

private theorem fin4_sum_injective {α β : Type*} {f : Fin 4 → α ⊕ β}
    {a₀ a₁ : α} {b₀ b₁ : β}
    (h0 : f 0 = .inl a₀) (h1 : f 1 = .inr b₀) (h2 : f 2 = .inl a₁) (h3 : f 3 = .inr b₁) :
    Function.Injective f ↔ a₀ ≠ a₁ ∧ b₀ ≠ b₁ := by
  constructor
  · intro hf
    exact ⟨fun h ↦ by have := hf ((h0.trans (congrArg Sum.inl h)).trans h2.symm); contradiction,
      fun h ↦ by have := hf ((h1.trans (congrArg Sum.inr h)).trans h3.symm); contradiction⟩
  · rintro ⟨ha, hb⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]

private theorem four_turaevBoundaryCircle_injective_iff (D : PDCode n) (p : Fin n) :
    (Function.Injective fun k : Fin 4 ↦
      (Quotient.mk _ (D.crossing p k, true) : TuraevBoundaryCircle D)) ↔
      #(D.circlesAt (fun _ ↦ true) p) = 2 ∧ #(D.circlesAt (fun _ ↦ false) p) = 2 := by
  let φ : Fin 4 → D.CrossingCircle (fun _ ↦ true) ⊕ D.CrossingCircle (fun _ ↦ false) :=
    fun k ↦ turaevBoundaryEquiv D (Quotient.mk _ (D.crossing p k, true))
  have hinj_iff :
      (Function.Injective fun k : Fin 4 ↦
        (Quotient.mk _ (D.crossing p k, true) : TuraevBoundaryCircle D)) ↔
        Function.Injective φ :=
    ⟨fun h a b hab ↦ h ((turaevBoundaryEquiv D).injective hab),
      fun h a b hab ↦ h (congrArg (turaevBoundaryEquiv D) hab)⟩
  have hφ (k : Fin 4) :
      φ k = if D.isOver p k then Sum.inr ⟦D.crossing p k⟧ else Sum.inl ⟦D.crossing p k⟧ := by
    have hcol : turaevFlagColor D (D.crossing p k, true) = D.isOver p k := by
      dsimp [turaevFlagColor]
      exact D.halfEdgeIsOver_crossing p k
    change (if turaevFlagColor D (D.crossing p k, true) then Sum.inr ⟦D.crossing p k⟧
      else Sum.inl ⟦D.crossing p k⟧) = _
    rw [hcol]
  rw [hinj_iff, D.card_circlesAt_eq_two_iff (fun _ ↦ true) p,
    D.card_circlesAt_eq_two_iff (fun _ ↦ false) p]
  cases hov : D.overPair p
  · have hswap : Function.Injective φ ↔ Function.Injective (Sum.swap ∘ φ) := by
      refine ⟨fun h a b hab ↦ h ?_, fun h a b hab ↦ h (congrArg Sum.swap hab)⟩
      rw [← Sum.swap_swap (φ a), ← Sum.swap_swap (φ b)]
      exact congrArg Sum.swap hab
    have hsum :
        Function.Injective (Sum.swap ∘ φ) ↔
          (⟦D.crossing p 0⟧ : D.CrossingCircle (fun _ ↦ false)) ≠ ⟦D.crossing p 2⟧ ∧
            (⟦D.crossing p 1⟧ : D.CrossingCircle (fun _ ↦ true)) ≠ ⟦D.crossing p 3⟧ :=
      fin4_sum_injective
        (by rw [Function.comp_apply, hφ, D.isOver_def, hov]; simp)
        (by rw [Function.comp_apply, hφ, D.isOver_def, hov]; simp)
        (by rw [Function.comp_apply, hφ, D.isOver_def, hov]; simp)
        (by rw [Function.comp_apply, hφ, D.isOver_def, hov]; simp)
    have hch : D.smoothingChoice (fun _ ↦ true) p = false := by simp [hov]
    have h30 : (⟦D.crossing p 3⟧ : D.CrossingCircle (fun _ ↦ true)) = ⟦D.crossing p 0⟧ := by
      have hs := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := fun _ ↦ true) p 0
      rwa [hch, show slotSmoothing false 0 = 3 by rw [slotSmoothing_false]; decide] at hs
    have h12 : (⟦D.crossing p 1⟧ : D.CrossingCircle (fun _ ↦ true)) = ⟦D.crossing p 2⟧ := by
      have hs := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := fun _ ↦ true) p 2
      rwa [hch, show slotSmoothing false 2 = 1 by rw [slotSmoothing_false]; decide] at hs
    rw [hswap, hsum, h12, h30, ne_comm (a := (⟦D.crossing p 2⟧ : D.CrossingCircle (fun _ ↦ true))),
      and_comm]
  · have hsum :
        Function.Injective φ ↔
          (⟦D.crossing p 0⟧ : D.CrossingCircle (fun _ ↦ true)) ≠ ⟦D.crossing p 2⟧ ∧
            (⟦D.crossing p 1⟧ : D.CrossingCircle (fun _ ↦ false)) ≠ ⟦D.crossing p 3⟧ :=
      fin4_sum_injective
        (by rw [hφ, D.isOver_def, hov]; simp)
        (by rw [hφ, D.isOver_def, hov]; simp)
        (by rw [hφ, D.isOver_def, hov]; simp)
        (by rw [hφ, D.isOver_def, hov]; simp)
    have hch : D.smoothingChoice (fun _ ↦ false) p = false := by simp [hov]
    have h30 : (⟦D.crossing p 3⟧ : D.CrossingCircle (fun _ ↦ false)) = ⟦D.crossing p 0⟧ := by
      have hs := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := fun _ ↦ false) p 0
      rwa [hch, show slotSmoothing false 0 = 3 by rw [slotSmoothing_false]; decide] at hs
    have h12 : (⟦D.crossing p 1⟧ : D.CrossingCircle (fun _ ↦ false)) = ⟦D.crossing p 2⟧ := by
      have hs := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := fun _ ↦ false) p 2
      rwa [hch, show slotSmoothing false 2 = 1 by rw [slotSmoothing_false]; decide] at hs
    rw [hsum, h12, h30, ne_comm (a := (⟦D.crossing p 2⟧ : D.CrossingCircle (fun _ ↦ false)))]

/-- A diagram `D` is adequate if and only if the four boundary components of $\partial F(D)$
meeting the four corners of each real crossing `p` are pairwise distinct (`3_VAdequate.tex`,
Remark 3.2). -/
theorem isAdequate_iff_four_turaevBoundaryCircle_distinct (D : PDCode n) :
    D.IsAdequate ↔
      ∀ (p : Fin n),
        Function.Injective fun k : Fin 4 ↦
          (Quotient.mk _ (D.crossing p k, true) : TuraevBoundaryCircle D) := by
  rw [isAdequate_iff, isPlusAdequate_iff, isMinusAdequate_iff, ← forall_and]
  exact forall_congr' fun p ↦ (four_turaevBoundaryCircle_injective_iff D p).symm

end TuraevComplex

/-! ### Orientability of the Turaev surface -/

section Orientability

variable {n : ℕ}

/-- **Orientability of the Turaev surface $T_D$**: the twisted fat frame flag graph
`(TuraevFlag n, turaevFlagV0, turaevFlagV1 D, turaevFlagE D)` is bipartite (admits a global
orientation assignment `ε : TuraevFlag n → Bool` reversed by every edge, vertex-corner, and
band involution). -/
def IsOrientableTuraev (D : PDCode n) : Prop :=
  ∃ ε : TuraevFlag n → Bool,
    (∀ f, ε (turaevFlagV0 f) ≠ ε f) ∧
    (∀ f, ε (turaevFlagV1 D f) ≠ ε f) ∧
    (∀ f, ε (turaevFlagE D f) ≠ ε f)

/-- Definitional equality for `IsOrientableTuraev`. -/
theorem isOrientableTuraev_def (D : PDCode n) :
    IsOrientableTuraev D =
      (∃ ε : TuraevFlag n → Bool,
        (∀ f, ε (turaevFlagV0 f) ≠ ε f) ∧
        (∀ f, ε (turaevFlagV1 D f) ≠ ε f) ∧
        (∀ f, ε (turaevFlagE D f) ≠ ε f)) :=
  (rfl)

/-- Every crossingless diagram has an orientable Turaev surface (disjoint spheres $S^2$). -/
theorem isOrientableTuraev_of_zero (D : PDCode 0) : IsOrientableTuraev D :=
  ⟨fun f ↦ f.2, fun f ↦ f.1.elim0, fun f ↦ f.1.elim0, fun f ↦ f.1.elim0⟩

/-- For an alternating diagram, no band of the fat frame is twisted (`F(D) = F'(D)`). -/
theorem IsAlternating.turaevFlagE_eq_untwisted {D : PDCode n} (hAlt : D.IsAlternating)
    (f : TuraevFlag n) : turaevFlagE D f = (D.edgePair.val f.1, !f.2) := by
  have hne : D.halfEdgeIsOver f.1 ≠ D.halfEdgeIsOver (D.edgePair.val f.1) := by
    rw [isAlternating_iff.mp hAlt f.1]
    cases D.halfEdgeIsOver f.1 <;> decide
  simp [turaevFlagE, beq_false_of_ne hne]

/-- Alternating diagrams have untwisted fat frames and orientable Turaev surfaces. -/
theorem IsAlternating.isOrientableTuraev {D : PDCode n} (hAlt : D.IsAlternating) :
    IsOrientableTuraev D := by
  refine ⟨fun f ↦ f.2, fun ⟨_, s⟩ ↦ by cases s <;> simp [turaevFlagV0],
    fun ⟨_, s⟩ ↦ by cases s <;> simp [turaevFlagV1], fun ⟨_, s⟩ ↦ ?_⟩
  rw [IsAlternating.turaevFlagE_eq_untwisted hAlt]
  cases s <;> simp

/-! #### Planar checkerboard 2-colorability over `ZMod 2` and planar orientability -/

private abbrev ArcOrbit (D : PDCode n) : Type :=
  Quotient (SameCycle.setoid D.edgePair.val)

private noncomputable local instance instFintypeArcOrbit (D : PDCode n) : Fintype (ArcOrbit D) :=
  Fintype.ofFinite (ArcOrbit D)

private noncomputable local instance instFintypeMonodromyOrbit (D : PDCode n) :
    Fintype D.toPermutationTriple.MonodromyOrbit :=
  Fintype.ofFinite D.toPermutationTriple.MonodromyOrbit

private theorem card_arcOrbit (D : PDCode n) : Fintype.card (ArcOrbit D) = 2 * n := by
  rw [← Nat.card_eq_fintype_card, ← orbitCount_def, D.orbitCount_edgePair]

private theorem arcCoboundary_wellDefined (D : PDCode n) (φ : D.Face → ZMod 2)
    {x y : Fin (4 * n)} (h : D.edgePair.val.SameCycle x y) :
    φ (D.face x) + φ (D.face (D.edgePair.val x)) =
      φ (D.face y) + φ (D.face (D.edgePair.val y)) := by
  rcases (edgePair_sameCycle_iff D).mp h with rfl | rfl
  · rfl
  · rw [D.edgePair.apply_apply, add_comm]

private noncomputable def arcCoboundary (D : PDCode n) :
    (D.Face → ZMod 2) →ₗ[ZMod 2] (ArcOrbit D → ZMod 2) where
  toFun φ := Quotient.lift (fun x ↦ φ (D.face x) + φ (D.face (D.edgePair.val x)))
    (fun _ _ h ↦ arcCoboundary_wellDefined D φ h)
  map_add' φ ψ := by
    ext a
    induction a using Quotient.ind with | _ x
    change (φ (D.face x) + ψ (D.face x)) +
        (φ (D.face (D.edgePair.val x)) + ψ (D.face (D.edgePair.val x))) =
      (φ (D.face x) + φ (D.face (D.edgePair.val x))) +
        (ψ (D.face x) + ψ (D.face (D.edgePair.val x)))
    ring
  map_smul' c φ := by
    ext a
    induction a using Quotient.ind with | _ x
    change c * φ (D.face x) + c * φ (D.face (D.edgePair.val x)) =
      c * (φ (D.face x) + φ (D.face (D.edgePair.val x)))
    ring

private theorem arcCoboundary_apply (D : PDCode n) (φ : D.Face → ZMod 2) (x : Fin (4 * n)) :
    arcCoboundary D φ ⟦x⟧ = φ (D.face x) + φ (D.face (D.edgePair.val x)) :=
  rfl

private def vertexBoundary (D : PDCode n) :
    (ArcOrbit D → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun g i := ∑ k : Fin 4, g ⟦D.crossing i k⟧
  map_add' g h := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c g := by
    ext i
    simp [Finset.mul_sum]

private theorem vertexBoundary_apply (D : PDCode n) (g : ArcOrbit D → ZMod 2) (i : Fin n) :
    vertexBoundary D g i = ∑ k : Fin 4, g ⟦D.crossing i k⟧ :=
  rfl

private theorem face_edgePair_crossing_eq (D : PDCode n) (i : Fin n) (k : Fin 4) :
    D.face (D.edgePair.val (D.crossing i k)) = D.face (D.crossing i (k - 1)) := by
  have h1 : D.crossing i k = D.crossingRotation (D.crossing i (k - 1)) := by
    simp [sub_add_cancel]
  rw [h1, ← D.facePerm_apply, D.face_facePerm]

private theorem arcCoboundary_le_ker_vertexBoundary (D : PDCode n) :
    LinearMap.range (arcCoboundary D) ≤ LinearMap.ker (vertexBoundary D) := by
  rintro _ ⟨φ, rfl⟩
  rw [LinearMap.mem_ker]
  ext i
  rw [vertexBoundary_apply, Pi.zero_apply]
  simp_rw [arcCoboundary_apply, Finset.sum_add_distrib, face_edgePair_crossing_eq]
  have hshift : ∑ k : Fin 4, φ (D.face (D.crossing i (k - 1))) =
      ∑ k : Fin 4, φ (D.face (D.crossing i k)) :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin 4)) _ _ fun _ ↦ rfl
  rw [hshift, CharTwo.add_self_eq_zero]

private theorem ker_arcCoboundary_eq_const_monodromy (D : PDCode n)
    {φ : D.Face → ZMod 2} (hφ : φ ∈ LinearMap.ker (arcCoboundary D)) :
    ∀ x y : Fin (4 * n), y ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup x →
      φ (D.face x) = φ (D.face y) := by
  have hker := LinearMap.mem_ker.mp hφ
  have hstep_ep (x : Fin (4 * n)) : φ (D.face x) = φ (D.face (D.edgePair.val x)) := by
    have hx := congrFun hker ⟦x⟧
    rw [arcCoboundary_apply] at hx
    exact CharTwo.add_eq_zero.mp hx
  have hstep_rot (x : Fin (4 * n)) : φ (D.face x) = φ (D.face (D.crossingRotation x)) := by
    have h1 := hstep_ep (D.crossingRotation x)
    rw [← D.facePerm_apply, D.face_facePerm] at h1
    exact h1.symm
  have hgen : ∀ g ∈ D.toPermutationTriple.monodromyGroup,
      ∀ x : Fin (4 * n), φ (D.face x) = φ (D.face (g • x)) := by
    intro g hg
    rw [← D.toPermutationTriple.closure_pair_eq_monodromyGroup] at hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ x : Fin (4 * n), φ (D.face x) = φ (D.face (g • x)))
      ?_ (fun _ ↦ rfl) ?_ ?_ hg
    · rintro s (rfl | rfl) x
      · rw [toPermutationTriple_σ0, Perm.smul_def]
        exact hstep_rot x
      · rw [toPermutationTriple_σ1, Perm.smul_def]
        exact hstep_ep x
    · intro a b _ _ ha hb x
      rw [mul_smul]
      exact (hb x).trans (ha (b • x))
    · intro a _ ha x
      have h := ha (a⁻¹ • x)
      rw [smul_inv_smul] at h
      exact h.symm
  rintro x y ⟨⟨g, hg⟩, rfl⟩
  exact hgen g hg x

private noncomputable def kerArcCoboundaryEquiv (D : PDCode n) :
    LinearMap.ker (arcCoboundary D) ≃ₗ[ZMod 2]
      (D.toPermutationTriple.MonodromyOrbit → ZMod 2) where
  toFun φ := Quotient.lift (fun x ↦ φ.1 (D.face x)) fun x y hxy ↦
    ker_arcCoboundary_eq_const_monodromy D φ.2 x y (MulAction.mem_orbit_symm.mp hxy)
  map_add' φ ψ := by
    ext C
    induction C using Quotient.ind' with | _ x
    rfl
  map_smul' c φ := by
    ext C
    induction C using Quotient.ind' with | _ x
    rfl
  invFun ψ :=
    ⟨D.faceLift (fun x ↦ ψ (Quotient.mk'' x)) (fun x y hxy ↦
        congrArg ψ (Quotient.sound (MulAction.mem_orbit_symm.mp
          (D.mem_orbit_of_face_eq_face (D.face_eq_face_iff.mpr hxy))))), by
      rw [LinearMap.mem_ker]
      ext a
      induction a using Quotient.ind with | _ x
      rw [arcCoboundary_apply, Pi.zero_apply, D.faceLift_face, D.faceLift_face]
      have horb : (Quotient.mk'' (D.edgePair.val x) : D.toPermutationTriple.MonodromyOrbit) =
          Quotient.mk'' x :=
        Quotient.sound ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩
      rw [horb, CharTwo.add_self_eq_zero]⟩
  left_inv φ := by
    ext F
    obtain ⟨x, rfl⟩ := D.face_surjective F
    exact D.faceLift_face _ _ x
  right_inv ψ := by
    ext C
    induction C using Quotient.ind' with | _ x
    exact D.faceLift_face _ _ x

private def vertexOrbit (D : PDCode n) (i : Fin n) : D.toPermutationTriple.MonodromyOrbit :=
  Quotient.mk'' (D.crossing i 0)

private theorem crossingRotation_pow_crossing (D : PDCode n) (i : Fin n) (r : ℕ) :
    (D.crossingRotation ^ r) (D.crossing i 0) = D.crossing i (Fin.ofNat 4 r) := by
  induction r with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', Perm.mul_apply, ih, D.crossing_apply, D.crossingRotation_crossing]
      congr 1
      exact Fin.ext (by simp [Fin.ofNat_eq_cast, Fin.val_add, Nat.add_mod])

private theorem mk_monodromyOrbit_eq_vertexOrbit (D : PDCode n) (h : Fin (4 * n)) :
    (Quotient.mk'' h : D.toPermutationTriple.MonodromyOrbit) =
      vertexOrbit D (halfEdgeVertex D h) := by
  obtain ⟨i, k, rfl⟩ := exists_crossing_of_halfEdge D h
  rw [halfEdgeVertex_crossing, vertexOrbit]
  refine Quotient.sound ⟨⟨D.crossingRotation ^ k.val,
    pow_mem D.crossingRotation_mem_monodromyGroup k.val⟩, ?_⟩
  change (D.crossingRotation ^ k.val) (D.crossing i 0) = D.crossing i k
  rw [crossingRotation_pow_crossing, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

private theorem vertexOrbit_surjective (D : PDCode n) : Function.Surjective (vertexOrbit D) := by
  intro C
  induction C using Quotient.ind' with | _ h
  exact ⟨halfEdgeVertex D h, (mk_monodromyOrbit_eq_vertexOrbit D h).symm⟩

private noncomputable def compSum (D : PDCode n)
    [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (D.toPermutationTriple.MonodromyOrbit → ZMod 2) where
  toFun v C := ∑ i : Fin n with vertexOrbit D i = C, v i
  map_add' u v := by
    ext C
    simp [Finset.sum_add_distrib]
  map_smul' c v := by
    ext C
    simp [Finset.mul_sum]

private theorem compSum_apply (D : PDCode n) [DecidableEq D.toPermutationTriple.MonodromyOrbit]
    (v : Fin n → ZMod 2) (C : D.toPermutationTriple.MonodromyOrbit) :
    compSum D v C = ∑ i : Fin n with vertexOrbit D i = C, v i :=
  rfl

private theorem compSum_single (D : PDCode n) [DecidableEq D.toPermutationTriple.MonodromyOrbit]
    (i : Fin n) :
    compSum D (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) =
      Pi.single (vertexOrbit D i) (1 : ZMod 2) := by
  ext C
  rw [compSum_apply]
  by_cases hC : vertexOrbit D i = C
  · subst hC
    rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      have hi' : i ∈ Finset.filter (fun k ↦ vertexOrbit D k = vertexOrbit D i) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      exact absurd hi' hi
  · rw [Pi.single_eq_of_ne (Ne.symm hC), Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun h ↦ hC (h ▸ (Finset.mem_filter.mp hj).2)
    exact Pi.single_eq_of_ne hji _

private theorem compSum_surjective (D : PDCode n)
    [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    Function.Surjective (compSum D) := by
  intro w
  let rep : D.toPermutationTriple.MonodromyOrbit → Fin n :=
    fun C ↦ Classical.choose (vertexOrbit_surjective D C)
  have hrep (C : D.toPermutationTriple.MonodromyOrbit) : vertexOrbit D (rep C) = C :=
    Classical.choose_spec (vertexOrbit_surjective D C)
  refine ⟨∑ C : D.toPermutationTriple.MonodromyOrbit, w C • Pi.single (rep C) 1, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, compSum_single, hrep]
  ext C
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single C (fun C' _ hC' ↦ by simp [Pi.single_eq_of_ne hC'.symm]) (by simp)]
  simp

private theorem range_vertexBoundary_le_ker_compSum (D : PDCode n)
    [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    LinearMap.range (vertexBoundary D) ≤ LinearMap.ker (compSum D) := by
  rintro _ ⟨g, rfl⟩
  rw [LinearMap.mem_ker]
  ext C
  rw [compSum_apply, Pi.zero_apply]
  simp_rw [vertexBoundary_apply]
  have hsum_prod :
      (∑ i : Fin n with vertexOrbit D i = C, ∑ k : Fin 4, g ⟦D.crossing i k⟧) =
        ∑ p : Fin n × Fin 4 with vertexOrbit D p.1 = C, g ⟦D.crossing p.1 p.2⟧ := by
    simp_rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : vertexOrbit D i = C <;> simp [hi]
  let e : Fin n × Fin 4 ≃ Fin (4 * n) := (crossingSlotEquiv n).trans D.halfEdge
  have he (p : Fin n × Fin 4) : e p = D.crossing p.1 p.2 := (D.crossing_apply p.1 p.2).symm
  have hp_orb (p : Fin n × Fin 4) :
      vertexOrbit D p.1 = (Quotient.mk'' (e p) : D.toPermutationTriple.MonodromyOrbit) := by
    rw [he, mk_monodromyOrbit_eq_vertexOrbit, halfEdgeVertex_crossing]
  rw [hsum_prod]
  have heq_univ :
      (∑ p : Fin n × Fin 4 with vertexOrbit D p.1 = C, g ⟦D.crossing p.1 p.2⟧) =
        ∑ h : Fin (4 * n) with
          (Quotient.mk'' h : D.toPermutationTriple.MonodromyOrbit) = C, g ⟦h⟧ := by
    simp only [Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rw [hp_orb, he]
  rw [heq_univ]
  refine Finset.sum_involution (fun h _ ↦ D.edgePair.val h) ?_ ?_ ?_ ?_
  · intro h _
    have hm : (⟦D.edgePair.val h⟧ : ArcOrbit D) = ⟦h⟧ :=
      Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
    rw [hm, CharTwo.add_self_eq_zero]
  · intro h _ _
    exact D.edgePair.apply_ne h
  · intro h hh
    have hm : (Quotient.mk'' (D.edgePair.val h) : D.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk'' h :=
      Quotient.sound ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.trans (Finset.mem_filter.mp hh).2⟩
  · intro h _
    exact D.edgePair.apply_apply h

private theorem vertexBoundary_single (D : PDCode n) [DecidableEq (ArcOrbit D)] (x : Fin (4 * n)) :
    vertexBoundary D (Pi.single (⟦x⟧ : ArcOrbit D) (1 : ZMod 2) : ArcOrbit D → ZMod 2) =
      (Pi.single (halfEdgeVertex D x) (1 : ZMod 2) : Fin n → ZMod 2) +
        (Pi.single (halfEdgeVertex D (D.edgePair.val x)) (1 : ZMod 2) : Fin n → ZMod 2) := by
  ext i
  rw [vertexBoundary_apply, Pi.add_apply]
  have hterm (k : Fin 4) :
      (Pi.single (⟦x⟧ : ArcOrbit D) (1 : ZMod 2) : ArcOrbit D → ZMod 2) ⟦D.crossing i k⟧ =
        (if D.crossing i k = x then (1 : ZMod 2) else 0) +
          (if D.crossing i k = D.edgePair.val x then (1 : ZMod 2) else 0) := by
    by_cases hx : D.crossing i k = x
    · have hne : D.crossing i k ≠ D.edgePair.val x := by
        rw [hx]
        exact (D.edgePair.apply_ne x).symm
      rw [show (⟦D.crossing i k⟧ : ArcOrbit D) = ⟦x⟧ from congrArg Quotient.mk'' hx,
        Pi.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero]
    · by_cases hxe : D.crossing i k = D.edgePair.val x
      · have hmk : (⟦D.crossing i k⟧ : ArcOrbit D) = ⟦x⟧ := by
          rw [hxe]
          exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
        rw [hmk, Pi.single_eq_same, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          ite_eq_left_iff.mpr fun h ↦ absurd hxe h, zero_add]
      · have hne : (⟦D.crossing i k⟧ : ArcOrbit D) ≠ ⟦x⟧ := by
          intro hEq
          rcases (edgePair_sameCycle_iff D).mp (Quotient.exact hEq).symm with h1 | h2
          · exact hx h1
          · exact hxe h2
        rw [Pi.single_eq_of_ne hne, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          ite_eq_right_iff.mpr fun h ↦ absurd h hxe, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_at (y : Fin (4 * n)) :
      (∑ k : Fin 4, if D.crossing i k = y then (1 : ZMod 2) else 0) =
        (Pi.single (halfEdgeVertex D y) (1 : ZMod 2) : Fin n → ZMod 2) i := by
    obtain ⟨j, l, rfl⟩ := exists_crossing_of_halfEdge D y
    rw [halfEdgeVertex_crossing]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, Finset.sum_eq_single l]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · intro k _ hkl
        exact ite_eq_right_iff.mpr fun hEq ↦ absurd (D.crossing_eq_crossing_iff.mp hEq).2 hkl
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    · rw [Pi.single_eq_of_ne hij, Finset.sum_eq_zero]
      intro k _
      have hne : D.crossing i k ≠ D.crossing j l :=
        fun hEq ↦ hij (D.crossing_eq_crossing_iff.mp hEq).1
      exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hne
  rw [hsum_at x, hsum_at (D.edgePair.val x)]

private theorem single_add_single_mem_range_vertexBoundary (D : PDCode n)
    {x y : Fin (4 * n)}
    (hxy : y ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup x) :
    (Pi.single (halfEdgeVertex D x) (1 : ZMod 2) : Fin n → ZMod 2) +
        (Pi.single (halfEdgeVertex D y) (1 : ZMod 2) : Fin n → ZMod 2) ∈
      LinearMap.range (vertexBoundary D) := by
  classical
  have hadd_self (i : Fin n) :
      (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) +
        (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = 0 := by
    ext j
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hgen : ∀ g ∈ D.toPermutationTriple.monodromyGroup,
      ∀ x : Fin (4 * n),
        (Pi.single (halfEdgeVertex D x) (1 : ZMod 2) : Fin n → ZMod 2) +
            (Pi.single (halfEdgeVertex D (g • x)) (1 : ZMod 2) : Fin n → ZMod 2) ∈
          LinearMap.range (vertexBoundary D) := by
    intro g hg
    rw [← D.toPermutationTriple.closure_pair_eq_monodromyGroup] at hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ x : Fin (4 * n),
        (Pi.single (halfEdgeVertex D x) (1 : ZMod 2) : Fin n → ZMod 2) +
          (Pi.single (halfEdgeVertex D (g • x)) (1 : ZMod 2) : Fin n → ZMod 2) ∈
        LinearMap.range (vertexBoundary D))
      ?_ ?_ ?_ ?_ hg
    · rintro s (rfl | rfl) x
      · rw [toPermutationTriple_σ0, Perm.smul_def, halfEdgeVertex_crossingRotation, hadd_self]
        exact zero_mem _
      · rw [toPermutationTriple_σ1, Perm.smul_def]
        exact ⟨Pi.single ⟦x⟧ 1, vertexBoundary_single D x⟩
    · intro x
      rw [one_smul, hadd_self]
      exact zero_mem _
    · intro a b _ _ ha hb x
      have hsum :
          (Pi.single (halfEdgeVertex D x) (1 : ZMod 2) : Fin n → ZMod 2) +
              (Pi.single (halfEdgeVertex D ((a * b) • x)) (1 : ZMod 2) : Fin n → ZMod 2) =
            ((Pi.single (halfEdgeVertex D x) (1 : ZMod 2) : Fin n → ZMod 2) +
                (Pi.single (halfEdgeVertex D (b • x)) (1 : ZMod 2) : Fin n → ZMod 2)) +
              ((Pi.single (halfEdgeVertex D (b • x)) (1 : ZMod 2) : Fin n → ZMod 2) +
                (Pi.single (halfEdgeVertex D (a • (b • x))) (1 : ZMod 2) : Fin n → ZMod 2)) := by
        ext i
        simp only [Pi.add_apply, mul_smul]
        rw [add_assoc, ← add_assoc
          ((Pi.single (halfEdgeVertex D (b • x)) (1 : ZMod 2) : Fin n → ZMod 2) i),
          CharTwo.add_self_eq_zero, zero_add]
      rw [hsum]
      exact add_mem (hb x) (ha (b • x))
    · intro a _ ha x
      have h := ha (a⁻¹ • x)
      rw [smul_inv_smul, add_comm] at h
      exact h
  obtain ⟨⟨g, hg⟩, rfl⟩ := hxy
  exact hgen g hg x

private theorem ker_compSum_le_range_vertexBoundary (D : PDCode n)
    [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    LinearMap.ker (compSum D) ≤ LinearMap.range (vertexBoundary D) := by
  intro v hv
  have hker := LinearMap.mem_ker.mp hv
  let rep : D.toPermutationTriple.MonodromyOrbit → Fin n :=
    fun C ↦ Classical.choose (vertexOrbit_surjective D C)
  have hrep (C : D.toPermutationTriple.MonodromyOrbit) : vertexOrbit D (rep C) = C :=
    Classical.choose_spec (vertexOrbit_surjective D C)
  have hv_eq : v = ∑ C : D.toPermutationTriple.MonodromyOrbit,
      ∑ i : Fin n with vertexOrbit D i = C,
        v i • ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) +
          (Pi.single (rep C) (1 : ZMod 2) : Fin n → ZMod 2)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add,
      Finset.sum_add_distrib]
    have h1 (C : D.toPermutationTriple.MonodromyOrbit) :
        (∑ i : Fin n with vertexOrbit D i = C,
            v i * (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j) =
          if vertexOrbit D j = C then v j else 0 := by
      by_cases hC : vertexOrbit D j = C
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hC hn, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          rw [Pi.single_eq_of_ne hij.symm, mul_zero]
        · intro hj
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hC⟩) hj
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hC, Finset.sum_eq_zero]
        intro i hi
        have hij : j ≠ i := fun h ↦ hC (h ▸ (Finset.mem_filter.mp hi).2)
        rw [Pi.single_eq_of_ne hij, mul_zero]
    have h2 (C : D.toPermutationTriple.MonodromyOrbit) :
        (∑ i : Fin n with vertexOrbit D i = C,
            v i * (Pi.single (rep C) (1 : ZMod 2) : Fin n → ZMod 2) j) = 0 := by
      rw [← Finset.sum_mul]
      have hsumC : (∑ i : Fin n with vertexOrbit D i = C, v i) = 0 := by
        simpa [compSum_apply] using congrFun hker C
      rw [hsumC, zero_mul]
    rw [Finset.sum_congr rfl fun C _ ↦ h1 C, Finset.sum_congr rfl fun C _ ↦ h2 C,
      Finset.sum_const_zero, add_zero,
      Finset.sum_ite_eq Finset.univ (vertexOrbit D j) (fun _ ↦ v j),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  rw [hv_eq]
  refine Submodule.sum_mem _ fun C _ ↦ Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  have horb_eq : (Quotient.mk'' (D.crossing i 0) : D.toPermutationTriple.MonodromyOrbit) =
      Quotient.mk'' (D.crossing (rep C) 0) :=
    (Finset.mem_filter.mp hi).2.trans (hrep C).symm
  have horb := MulAction.mem_orbit_symm.mp (Quotient.exact horb_eq)
  have hmem := single_add_single_mem_range_vertexBoundary D horb
  rwa [halfEdgeVertex_crossing, halfEdgeVertex_crossing] at hmem

private theorem range_arcCoboundary_eq_ker_vertexBoundary_of_isPlanar {D : PDCode n}
    (hD : D.IsPlanar) :
    LinearMap.range (arcCoboundary D) = LinearMap.ker (vertexBoundary D) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker_arc :
      Module.finrank (ZMod 2) (LinearMap.ker (arcCoboundary D)) =
        Fintype.card D.toPermutationTriple.MonodromyOrbit := by
    rw [(kerArcCoboundaryEquiv D).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hdim_arc :
      Module.finrank (ZMod 2) (LinearMap.range (arcCoboundary D)) +
          Module.finrank (ZMod 2) (LinearMap.ker (arcCoboundary D)) =
        Fintype.card D.Face := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (arcCoboundary D)
  have hface :
      Fintype.card D.Face = n + 2 * Fintype.card D.toPermutationTriple.MonodromyOrbit := by
    rw [PDCode.card_face_eq_faceCount, (D.isPlanar_iff_faceCount_eq).mp hD,
      Nat.card_eq_fintype_card]
  have hrange_arc :
      Module.finrank (ZMod 2) (LinearMap.range (arcCoboundary D)) =
        n + Fintype.card D.toPermutationTriple.MonodromyOrbit := by
    omega
  have hrange_comp_top : LinearMap.range (compSum D) = ⊤ :=
    LinearMap.range_eq_top.mpr (compSum_surjective D)
  have hdim_comp :
      Module.finrank (ZMod 2) (LinearMap.range (compSum D)) +
          Module.finrank (ZMod 2) (LinearMap.ker (compSum D)) = n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker (compSum D)
  have hrange_comp :
      Module.finrank (ZMod 2) (LinearMap.range (compSum D)) =
        Fintype.card D.toPermutationTriple.MonodromyOrbit := by
    rw [hrange_comp_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hvb_eq : LinearMap.range (vertexBoundary D) = LinearMap.ker (compSum D) :=
    le_antisymm (range_vertexBoundary_le_ker_compSum D)
      (ker_compSum_le_range_vertexBoundary D)
  have hdim_vb :
      Module.finrank (ZMod 2) (LinearMap.range (vertexBoundary D)) +
          Module.finrank (ZMod 2) (LinearMap.ker (vertexBoundary D)) = 2 * n := by
    simpa [Module.finrank_fintype_fun_eq_card, card_arcOrbit] using
      LinearMap.finrank_range_add_finrank_ker (vertexBoundary D)
  have hker_vb :
      Module.finrank (ZMod 2) (LinearMap.ker (vertexBoundary D)) =
        n + Fintype.card D.toPermutationTriple.MonodromyOrbit := by
    rw [hvb_eq] at hdim_vb
    omega
  exact Submodule.eq_of_le_of_finrank_eq (arcCoboundary_le_ker_vertexBoundary D)
    (hrange_arc.trans hker_vb.symm)

/-- **Planar checkerboard 2-coloring**: the face graph of any planar PD-code admits a proper
`ZMod 2`-coloring assigning distinct colors to the two faces separated by every half-edge. -/
theorem exists_face_twoColoring_of_isPlanar {D : PDCode n} (hD : D.IsPlanar) :
    ∃ col : D.Face → ZMod 2,
      ∀ h : Fin (4 * n), col (D.face h) ≠ col (D.face (D.edgePair.val h)) := by
  let constOne : ArcOrbit D → ZMod 2 := fun _ ↦ 1
  have hker : constOne ∈ LinearMap.ker (vertexBoundary D) := by
    rw [LinearMap.mem_ker]
    ext i
    rw [vertexBoundary_apply, Pi.zero_apply]
    change ∑ _ : Fin 4, (1 : ZMod 2) = 0
    decide
  rw [← range_arcCoboundary_eq_ker_vertexBoundary_of_isPlanar hD] at hker
  obtain ⟨col, hcol⟩ := hker
  refine ⟨col, fun h hEq ↦ ?_⟩
  have h1 := congrFun hcol ⟦h⟧
  rw [arcCoboundary_apply] at h1
  rw [hEq, CharTwo.add_self_eq_zero] at h1
  exact zero_ne_one h1

private def flagFace (D : PDCode n) (f : TuraevFlag n) : D.Face :=
  if f.2 then D.face f.1 else D.face (D.edgePair.val f.1)

private theorem flagFace_true (D : PDCode n) (h : Fin (4 * n)) :
    flagFace D (h, true) = D.face h :=
  rfl

private theorem flagFace_false (D : PDCode n) (h : Fin (4 * n)) :
    flagFace D (h, false) = D.face (D.edgePair.val h) :=
  rfl

private theorem flagFace_v1 (D : PDCode n) (f : TuraevFlag n) :
    flagFace D (turaevFlagV1 D f) = flagFace D f := by
  rcases f with ⟨h, _ | _⟩
  · have hp : D.facePerm (D.crossingRotation⁻¹ h) = D.edgePair.val h := by
      rw [D.facePerm_apply, Equiv.Perm.inv_def, D.crossingRotation.apply_symm_apply]
    change D.face (D.crossingRotation⁻¹ h) = D.face (D.edgePair.val h)
    rw [← hp, D.face_facePerm]
  · change D.face (D.edgePair.val (D.crossingRotation h)) = D.face h
    rw [← D.facePerm_apply, D.face_facePerm]

private theorem zmod2_decide_eq_one_of_ne {a b : ZMod 2} (h : a ≠ b) :
    decide (a = 1) = !decide (b = 1) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private theorem xor_ne_of_left {a₁ a₂ b : Bool} (ha : a₁ = !a₂) :
    Bool.xor a₁ b ≠ Bool.xor a₂ b := by
  cases a₂ <;> cases b <;> simp [ha]

private theorem xor_ne_of_right {a b₁ b₂ : Bool} (hb : b₁ = !b₂) :
    Bool.xor a b₁ ≠ Bool.xor a b₂ := by
  cases a <;> cases b₂ <;> simp [hb]

/-- **Planar Turaev surface orientability**: every planar link diagram has an orientable
Turaev surface $T_D$. -/
theorem IsPlanar.isOrientableTuraev {D : PDCode n} (hD : D.IsPlanar) :
    IsOrientableTuraev D := by
  obtain ⟨col, hcol⟩ := exists_face_twoColoring_of_isPlanar hD
  let ε : TuraevFlag n → Bool :=
    fun f ↦ Bool.xor (decide (col (flagFace D f) = 1)) (!D.halfEdgeIsOver f.1)
  refine ⟨ε, ?_, ?_, ?_⟩
  · rintro ⟨h, _ | _⟩
    · change Bool.xor (decide (col (D.face h) = 1)) (!D.halfEdgeIsOver h) ≠
        Bool.xor (decide (col (D.face (D.edgePair.val h)) = 1)) (!D.halfEdgeIsOver h)
      exact xor_ne_of_left (zmod2_decide_eq_one_of_ne (hcol h))
    · change Bool.xor (decide (col (D.face (D.edgePair.val h)) = 1)) (!D.halfEdgeIsOver h) ≠
        Bool.xor (decide (col (D.face h) = 1)) (!D.halfEdgeIsOver h)
      exact xor_ne_of_left (zmod2_decide_eq_one_of_ne (hcol h).symm)
  · rintro ⟨h, s⟩
    change Bool.xor (decide (col (flagFace D (turaevFlagV1 D (h, s))) = 1))
        (!D.halfEdgeIsOver (turaevFlagV1 D (h, s)).1) ≠
      Bool.xor (decide (col (flagFace D (h, s)) = 1)) (!D.halfEdgeIsOver h)
    rw [flagFace_v1]
    have hover : D.halfEdgeIsOver (turaevFlagV1 D (h, s)).1 = !D.halfEdgeIsOver h := by
      rcases s with _ | _
      · dsimp [turaevFlagV1]
        have h0 := D.halfEdgeIsOver_crossingRotation (D.crossingRotation⁻¹ h)
        rw [Equiv.Perm.inv_def, D.crossingRotation.apply_symm_apply] at h0
        cases h1 : D.halfEdgeIsOver h <;>
          cases h2 : D.halfEdgeIsOver (D.crossingRotation.symm h) <;> simp_all
      · dsimp [turaevFlagV1]
        exact D.halfEdgeIsOver_crossingRotation h
    exact xor_ne_of_right (congrArg Bool.not hover)
  · rintro ⟨h, s⟩
    change Bool.xor (decide (col (flagFace D (turaevFlagE D (h, s))) = 1))
        (!D.halfEdgeIsOver (turaevFlagE D (h, s)).1) ≠
      Bool.xor (decide (col (flagFace D (h, s)) = 1)) (!D.halfEdgeIsOver h)
    by_cases hov : D.halfEdgeIsOver h = D.halfEdgeIsOver (D.edgePair.val h)
    · have he_eq : turaevFlagE D (h, s) = (D.edgePair.val h, s) := by
        dsimp [turaevFlagE]
        simp [hov]
      rw [he_eq, ← hov]
      refine xor_ne_of_left ?_
      cases s
      · rw [flagFace_false, flagFace_false, D.edgePair.apply_apply]
        exact zmod2_decide_eq_one_of_ne (hcol h)
      · rw [flagFace_true, flagFace_true]
        exact zmod2_decide_eq_one_of_ne (hcol h).symm
    · have he_eq : turaevFlagE D (h, s) = (D.edgePair.val h, !s) := by
        dsimp [turaevFlagE]
        simp [hov]
      rw [he_eq]
      have hff : flagFace D (D.edgePair.val h, !s) = flagFace D (h, s) := by
        cases s
        · rw [Bool.not_false, flagFace_true, flagFace_false]
        · rw [Bool.not_true, flagFace_false, flagFace_true, D.edgePair.apply_apply]
      rw [hff]
      refine xor_ne_of_right ?_
      cases ha : D.halfEdgeIsOver h <;> cases hb : D.halfEdgeIsOver (D.edgePair.val h) <;>
        simp_all

/-- Minimal 1-crossing non-alternating virtual diagram (`0 ↔ 2`, `1 ↔ 3` around crossing `0`)
witnessing an unorientable Turaev surface. -/
def unorientableOneCrossingPDCode : PDCode 1 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv 1)
    (PerfectMatching.mk (Equiv.prodCongrRight fun _ : Fin 1 ↦ oppositeCrossingSlot)
      (fun ⟨_, _⟩ ↦ by
        simp only [Equiv.prodCongrRight_apply, isPerfectMatching_oppositeCrossingSlot,
          IsPerfectMatching.apply_apply])
      (fun ⟨_, k⟩ hEq ↦ by
        have hk := congrArg Prod.snd hEq
        exact Fin.oppositeCrossingSlot_ne k hk))
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true

/-- `unorientableOneCrossingPDCode` has an unorientable Turaev surface (`¬ IsOrientableTuraev`),
exhibiting an explicit 5-cycle in the flag involutions `(v₀, v₁, e)`. -/
theorem not_isOrientableTuraev_unorientableOneCrossingPDCode :
    ¬ IsOrientableTuraev unorientableOneCrossingPDCode := by
  rintro ⟨ε, hv0, hv1, he⟩
  let h : Fin 4 → Fin 4 := unorientableOneCrossingPDCode.crossing 0
  have hep (k : Fin 4) :
      unorientableOneCrossingPDCode.edgePair.val (h k) = h (oppositeCrossingSlot k) := by
    have hc : h k = (crossingSlotEquiv 1) (0, k) := by
      simp [h, crossing_apply, unorientableOneCrossingPDCode]
    rw [hc]
    simp [unorientableOneCrossingPDCode, crossing_apply, h]
  have hov (k : Fin 4) :
      unorientableOneCrossingPDCode.halfEdgeIsOver (h k) = decide (k = 1 ∨ k = 3) := by
    have ho : unorientableOneCrossingPDCode.overPair 0 = true := rfl
    rw [halfEdgeIsOver_crossing, isOver_def, ho]
    fin_cases k <;> simp
  have hrot (k : Fin 4) :
      unorientableOneCrossingPDCode.crossingRotation (h k) = h (k + 1) := by
    simpa [h, crossing_apply] using unorientableOneCrossingPDCode.crossingRotation_crossing 0 k
  have h1 : ε (h 2, true) ≠ ε (h 0, true) := by
    have hh := he (h 0, true)
    have he0 : turaevFlagE unorientableOneCrossingPDCode (h 0, true) = (h 2, true) := by
      dsimp [turaevFlagE]
      have hop : oppositeCrossingSlot (0 : Fin 4) = 2 := by
        rw [oppositeCrossingSlot_apply]
        decide
      rw [hep 0, hop, hov 0, hov 2]
      simp
    rwa [he0] at hh
  have h2 : ε (h 3, false) ≠ ε (h 2, true) := by
    have hh := hv1 (h 2, true)
    have hv : turaevFlagV1 unorientableOneCrossingPDCode (h 2, true) = (h 3, false) := by
      dsimp [turaevFlagV1]
      rw [hrot 2]
      rfl
    rwa [hv] at hh
  have h3 : ε (h 3, true) ≠ ε (h 3, false) := hv0 (h 3, false)
  have h4 : ε (h 0, false) ≠ ε (h 3, true) := by
    have hh := hv1 (h 3, true)
    have hv : turaevFlagV1 unorientableOneCrossingPDCode (h 3, true) = (h 0, false) := by
      dsimp [turaevFlagV1]
      rw [hrot 3]
      rfl
    rwa [hv] at hh
  have h5 : ε (h 0, true) ≠ ε (h 0, false) := hv0 (h 0, false)
  cases hc0 : ε (h 0, true) <;> cases hc2 : ε (h 2, true) <;> cases hc3f : ε (h 3, false) <;>
    cases hc3t : ε (h 3, true) <;> cases hc0f : ε (h 0, false) <;> simp_all

end Orientability

end Papers.arxiv_2101_05999
