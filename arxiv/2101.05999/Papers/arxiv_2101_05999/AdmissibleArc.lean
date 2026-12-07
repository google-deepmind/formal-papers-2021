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

public import Papers.arxiv_2101_05999.StateFlips
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Planar

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Admissible Connecting Arcs of Smoothed PD-Codes

This module formalizes admissible connecting arcs of smoothed virtual and classical link diagrams
represented on `TauCeti.PDCode`, following Okamura–Sakai (`arXiv:2101.05999v2`), Definition
`\ref{DefAdmissible}`, Figure `\ref{image_admissible}`, and Section 4.2, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.05999».admissibleSlot`, `Papers.«arxiv-2101.05999».IsAdmissibleArc`:
  parallel-orientation admissibility of a connecting arc at crossing `c` in `D(s)`.
* `Papers.«arxiv-2101.05999».not_sameCycle_admissibleSlot_iff_sameCycle_smoothingTurn`,
  `Papers.«arxiv-2101.05999».isAdmissibleArc_iff_card_eq_two_or_sameCycle_smoothingTurn`,
  `Papers.«arxiv-2101.05999».isAdmissibleArc_of_card_circlesAt_eq_one_iff_forall_orbit`:
  directed traversal and orientation-universal characterizations.
* `Papers.«arxiv-2101.05999».isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_one`,
  `Papers.«arxiv-2101.05999».isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le`:
  circle-count criterion (`\sharp D(s(1)) ≤ \sharp D(s)` iff admissible).
* `Papers.«arxiv-2101.05999».IsPlanar.isAdmissibleArc_iff_card_circlesAt_eq_two`: planar
  diagrams admit no single-circle admissible connecting arcs.
-/

public section

namespace Papers.arxiv_2101_05999

open Equiv Equiv.Perm Finset TauCeti TauCeti.PDCode

section AdmissibleArc

variable {n m : ℕ}

/-- The canonical reference slot at crossing `c` for the local smoothing chosen by `s`: slot `1`
when `D.smoothingChoice s c = true` (which pairs `0`-`1` and `2`-`3`) and slot `0` when
`D.smoothingChoice s c = false` (which pairs `0`-`3` and `1`-`2`). Together with its opposite slot
`admissibleSlot D s c + 2`, these are the two slots at `c` exchanged by turning counterclockwise
and following the local smoothing. -/
def admissibleSlot (D : PDCode n) (s : Fin n → Bool) (c : Fin n) : Fin 4 :=
  bif D.smoothingChoice s c then 1 else 0

/-- Definitional equality for `admissibleSlot`. -/
theorem admissibleSlot_def (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    admissibleSlot D s c = bif D.smoothingChoice s c then 1 else 0 :=
  (rfl)

/-- When `D.smoothingChoice s c = true`, `admissibleSlot D s c` equals `1`. -/
@[simp]
theorem admissibleSlot_of_smoothingChoice_true {D : PDCode n} {s : Fin n → Bool} {c : Fin n}
    (h : D.smoothingChoice s c = true) : admissibleSlot D s c = 1 := by
  simp [admissibleSlot_def, h]

/-- When `D.smoothingChoice s c = false`, `admissibleSlot D s c` equals `0`. -/
@[simp]
theorem admissibleSlot_of_smoothingChoice_false {D : PDCode n} {s : Fin n → Bool} {c : Fin n}
    (h : D.smoothingChoice s c = false) : admissibleSlot D s c = 0 := by
  simp [admissibleSlot_def, h]

/-- Mirror reflection negates the state in `admissibleSlot`. -/
@[simp]
theorem admissibleSlot_mirror (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    admissibleSlot D.mirror s c = admissibleSlot D (fun i ↦ !s i) c := by
  simp [admissibleSlot_def]

/-- Relabelling half-edges and crossings transports `admissibleSlot` along `cross`. -/
@[simp]
theorem admissibleSlot_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (s : Fin m → Bool) (c : Fin m) :
    admissibleSlot (D.relabel half cross) s c =
      admissibleSlot D (s ∘ cross) (cross.symm c) := by
  simp [admissibleSlot_def]

/-- The reference slot `admissibleSlot D s c` differs from its opposite slot. -/
theorem admissibleSlot_ne_add_two (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    admissibleSlot D s c ≠ admissibleSlot D s c + 2 := by
  have h : ∀ u : Fin 4, u ≠ u + 2 := by decide
  exact h _

/-- **Admissible connecting arc** at crossing `c` in the smoothed diagram `D(s)`: either the
connecting arc at `c` joins two distinct circle components of `D(s)`, or both endpoints lie on a
single circle component of `D(s)` and the two opposite slots `u = admissibleSlot D s c` and `u + 2`
do not lie on the same directed traversal orbit of `D.statePerm s` (equivalently, every
orientation of that component traverses the two smoothed strands at `c` in parallel). -/
def IsAdmissibleArc (D : PDCode n) (s : Fin n → Bool) (c : Fin n) : Prop :=
  #(D.circlesAt s c) = 2 ∨
    (#(D.circlesAt s c) = 1 ∧
      ¬ (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
          (D.crossing c (admissibleSlot D s c + 2)))

/-- Definitional equality characterizing `IsAdmissibleArc`. -/
theorem isAdmissibleArc_def (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    IsAdmissibleArc D s c =
      (#(D.circlesAt s c) = 2 ∨
        (#(D.circlesAt s c) = 1 ∧
          ¬ (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
              (D.crossing c (admissibleSlot D s c + 2)))) :=
  (rfl)

/-- Equivalence characterizing `IsAdmissibleArc`. -/
@[grind =]
theorem isAdmissibleArc_iff {D : PDCode n} {s : Fin n → Bool} {c : Fin n} :
    IsAdmissibleArc D s c ↔
      #(D.circlesAt s c) = 2 ∨
        (#(D.circlesAt s c) = 1 ∧
          ¬ (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
              (D.crossing c (admissibleSlot D s c + 2))) :=
  Iff.rfl

/-- Decidability of `IsAdmissibleArc`. -/
local instance instDecidableIsAdmissibleArc (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    Decidable (IsAdmissibleArc D s c) :=
  inferInstanceAs (Decidable
    (#(D.circlesAt s c) = 2 ∨
      (#(D.circlesAt s c) = 1 ∧
        ¬ (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
            (D.crossing c (admissibleSlot D s c + 2)))))

/-- Any connecting arc joining two distinct circles of `D(s)` is admissible. -/
theorem IsAdmissibleArc.of_card_circlesAt_eq_two {D : PDCode n} {s : Fin n → Bool} {c : Fin n}
    (h : #(D.circlesAt s c) = 2) : IsAdmissibleArc D s c :=
  Or.inl h

/-! ### Parallel-orientation characterizations of admissible single-circle arcs -/

private theorem statePerm_edgePair_apply (D : PDCode n) (s : Fin n → Bool) (x : Fin (4 * n)) :
    D.statePerm s (D.edgePair.val x) = D.smoothingTurn (D.smoothingChoice s) x := by
  rw [statePerm_apply, D.edgePair.apply_apply]

private theorem smoothingTurn_conj_statePerm (D : PDCode n) (s : Fin n → Bool) :
    D.smoothingTurn (D.smoothingChoice s) * D.statePerm s *
        (D.smoothingTurn (D.smoothingChoice s))⁻¹ =
      (D.statePerm s)⁻¹ := by
  have hσσ : D.smoothingTurn (D.smoothingChoice s) * D.smoothingTurn (D.smoothingChoice s) = 1 :=
    Equiv.ext (D.smoothingTurn_apply_apply _)
  have hαα : D.edgePair.val * D.edgePair.val = 1 := Equiv.ext D.edgePair.apply_apply
  rw [statePerm_def, mul_inv_rev, inv_eq_of_mul_eq_one_right hσσ,
    inv_eq_of_mul_eq_one_right hαα, ← mul_assoc, hσσ, one_mul]

private theorem sameCycle_statePerm_smoothingTurn_iff (D : PDCode n) (s : Fin n → Bool)
    {x y : Fin (4 * n)} :
    (D.statePerm s).SameCycle (D.smoothingTurn (D.smoothingChoice s) x)
        (D.smoothingTurn (D.smoothingChoice s) y) ↔
      (D.statePerm s).SameCycle x y := by
  set σ := D.smoothingTurn (D.smoothingChoice s)
  have hσσ : σ * σ = 1 := Equiv.ext (D.smoothingTurn_apply_apply _)
  have hstep {a b : Fin (4 * n)} (h : (D.statePerm s).SameCycle a b) :
      (D.statePerm s).SameCycle (σ a) (σ b) := by
    rw [← sameCycle_inv, ← smoothingTurn_conj_statePerm D s, sameCycle_conj]
    simpa [σ, inv_eq_of_mul_eq_one_right hσσ, ← Perm.mul_apply, hσσ] using h
  refine ⟨fun h ↦ ?_, hstep⟩
  simpa [σ] using hstep h

private theorem not_sameCycle_statePerm_smoothingTurn_self (D : PDCode n) (s : Fin n → Bool)
    (x : Fin (4 * n)) :
    ¬ (D.statePerm s).SameCycle x (D.smoothingTurn (D.smoothingChoice s) x) := by
  intro h
  have hrev := (isPerfectMatching_iff.mp (D.isPerfectMatching_stateCycleReversal s)).2 ⟦x⟧
  rw [stateCycleReversal_mk] at hrev
  refine hrev (Quotient.sound ?_)
  rw [← statePerm_edgePair_apply D s x, sameCycle_apply_right] at h
  exact h.symm

private theorem mk_eq_mk_iff_sameCycle_or_smoothingTurn (D : PDCode n) (s : Fin n → Bool)
    {x y : Fin (4 * n)} :
    (⟦x⟧ : D.CrossingCircle s) = ⟦y⟧ ↔
      (D.statePerm s).SameCycle x y ∨
        (D.statePerm s).SameCycle x (D.smoothingTurn (D.smoothingChoice s) y) := by
  rw [CrossingCircle.mk_eq_mk_iff]
  refine or_congr_right ?_
  rw [← sameCycle_apply_left (f := D.statePerm s), statePerm_edgePair_apply,
    ← sameCycle_statePerm_smoothingTurn_iff D s, smoothingTurn_apply_apply]

private theorem mk_crossing_eq_of_card_circlesAt_eq_one {D : PDCode n} {s : Fin n → Bool}
    {c : Fin n} (hs : #(D.circlesAt s c) = 1) (k₁ k₂ : Fin 4) :
    (⟦D.crossing c k₁⟧ : D.CrossingCircle s) = ⟦D.crossing c k₂⟧ := by
  obtain ⟨C, hC⟩ := card_eq_one.mp hs
  have h₁ : (⟦D.crossing c k₁⟧ : D.CrossingCircle s) = C :=
    mem_singleton.mp (hC ▸ D.mk_crossing_mem_circlesAt s c k₁)
  have h₂ : (⟦D.crossing c k₂⟧ : D.CrossingCircle s) = C :=
    mem_singleton.mp (hC ▸ D.mk_crossing_mem_circlesAt s c k₂)
  exact h₁.trans h₂.symm

/-- When a single circle of `D(s)` passes through crossing `c`, the two opposite slots
`u = admissibleSlot D s c` and `u + 2` lie in distinct directed traversal orbits of `D.statePerm s`
if and only if `D.crossing c u` shares its directed traversal orbit with the local-smoothing
partner of `D.crossing c (u + 2)` (parallel local traversal across the connecting arc). -/
theorem not_sameCycle_admissibleSlot_iff_sameCycle_smoothingTurn {D : PDCode n}
    {s : Fin n → Bool} {c : Fin n} (hs : #(D.circlesAt s c) = 1) :
    ¬ (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
        (D.crossing c (admissibleSlot D s c + 2)) ↔
      (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
        (D.smoothingTurn (D.smoothingChoice s) (D.crossing c (admissibleSlot D s c + 2))) := by
  have hcirc := mk_crossing_eq_of_card_circlesAt_eq_one hs
    (admissibleSlot D s c) (admissibleSlot D s c + 2)
  rw [mk_eq_mk_iff_sameCycle_or_smoothingTurn] at hcirc
  constructor
  · exact hcirc.resolve_left
  · intro hpar hanti
    exact not_sameCycle_statePerm_smoothingTurn_self D s _ (hanti.symm.trans hpar)

/-- Positive characterization of admissible connecting arcs: either two distinct smoothed circles
pass through `c`, or the reference half-edge `D.crossing c (admissibleSlot D s c)` shares its
directed traversal orbit with the smoothing partner of the opposite half-edge
`D.crossing c (admissibleSlot D s c + 2)`. -/
theorem isAdmissibleArc_iff_card_eq_two_or_sameCycle_smoothingTurn (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) :
    IsAdmissibleArc D s c ↔
      #(D.circlesAt s c) = 2 ∨
        (D.statePerm s).SameCycle (D.crossing c (admissibleSlot D s c))
          (D.smoothingTurn (D.smoothingChoice s) (D.crossing c (admissibleSlot D s c + 2))) := by
  rw [isAdmissibleArc_iff]
  refine or_congr_right ⟨fun ⟨hs, hnot⟩ ↦
    (not_sameCycle_admissibleSlot_iff_sameCycle_smoothingTurn hs).mp hnot, fun hpar ↦ ?_⟩
  have hmk : (⟦D.crossing c (admissibleSlot D s c)⟧ : D.CrossingCircle s) =
      ⟦D.crossing c (admissibleSlot D s c + 2)⟧ := by
    rw [mk_eq_mk_iff_sameCycle_or_smoothingTurn]
    exact Or.inr hpar
  have hs : #(D.circlesAt s c) = 1 := by
    rw [card_circlesAt_eq_one_iff]
    rw [admissibleSlot_def] at hmk
    cases hb : D.smoothingChoice s c
    · rw [hb, Bool.cond_false, zero_add] at hmk
      exact hmk
    · rw [hb, Bool.cond_true] at hmk
      have h13 : (1 : Fin 4) + 2 = 3 := by decide
      rw [h13] at hmk
      have h01 := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := s) c 1
      have h23 := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := s) c 3
      rw [hb] at h01 h23
      have hs1 : slotSmoothing true 1 = 0 := by rw [slotSmoothing_true]; decide
      have hs3 : slotSmoothing true 3 = 2 := by rw [slotSmoothing_true]; decide
      rw [hs1] at h01
      rw [hs3] at h23
      exact h01.trans (hmk.trans h23.symm)
  exact ⟨hs, (not_sameCycle_admissibleSlot_iff_sameCycle_smoothingTurn hs).mpr hpar⟩

/-- Orientation-universal characterization of admissibility when a single circle passes through
crossing `c`: `IsAdmissibleArc D s c` holds if and only if every directed traversal orbit `O` of
that circle exits the two smoothed strands at `c` in one of the two parallel pairs
`{u, σ (u + 2)}` or `{σ u, u + 2}` (where `u = admissibleSlot D s c` and `σ` is the smoothing
turn). -/
theorem isAdmissibleArc_of_card_circlesAt_eq_one_iff_forall_orbit {D : PDCode n}
    {s : Fin n → Bool} {c : Fin n} (hs : #(D.circlesAt s c) = 1) :
    IsAdmissibleArc D s c ↔
      ∀ O : Quotient (SameCycle.setoid (D.statePerm s)),
        (∃ k : Fin 4, ⟦D.crossing c k⟧ = O) →
          (⟦D.crossing c (admissibleSlot D s c)⟧ = O ∧
              ⟦D.smoothingTurn (D.smoothingChoice s)
                (D.crossing c (admissibleSlot D s c + 2))⟧ = O) ∨
            (⟦D.smoothingTurn (D.smoothingChoice s)
                (D.crossing c (admissibleSlot D s c))⟧ = O ∧
              ⟦D.crossing c (admissibleSlot D s c + 2)⟧ = O) := by
  set u := admissibleSlot D s c with hu
  set σ := D.smoothingTurn (D.smoothingChoice s)
  have hσk (k : Fin 4) :
      σ (D.crossing c k) = D.crossing c (slotSmoothing (D.smoothingChoice s c) k) := by
    simp [σ, crossing_apply]
  constructor
  · rintro hadm _ ⟨k, rfl⟩
    have hpar : (D.statePerm s).SameCycle (D.crossing c u) (σ (D.crossing c (u + 2))) := by
      rcases (isAdmissibleArc_iff_card_eq_two_or_sameCycle_smoothingTurn D s c).mp hadm with
        h2 | hpar
      · omega
      · exact hpar
    have hpar' : (D.statePerm s).SameCycle (σ (D.crossing c u)) (D.crossing c (u + 2)) := by
      have h := (sameCycle_statePerm_smoothingTurn_iff D s).mpr hpar
      simpa [σ] using h
    have hmk1 : (⟦D.crossing c u⟧ : Quotient (SameCycle.setoid (D.statePerm s))) =
        ⟦σ (D.crossing c (u + 2))⟧ := Quotient.sound hpar
    have hmk2 : (⟦σ (D.crossing c u)⟧ : Quotient (SameCycle.setoid (D.statePerm s))) =
        ⟦D.crossing c (u + 2)⟧ := Quotient.sound hpar'
    rw [hσk] at hmk1 hmk2
    rw [hσk, hσk]
    have hslot : ∀ (b : Bool) (w k : Fin 4), w = (bif b then 1 else 0) →
        (k = w ∨ k = slotSmoothing b (w + 2)) ∨ (k = slotSmoothing b w ∨ k = w + 2) := by
      intro b w k hw
      subst hw
      revert k
      cases b <;> simp only [Bool.cond_true, Bool.cond_false, slotSmoothing_true,
        slotSmoothing_false] <;> decide
    rcases hslot (D.smoothingChoice s c) u k (hu.trans (admissibleSlot_def D s c)) with
      (rfl | rfl) | (rfl | rfl)
    · exact Or.inl ⟨rfl, hmk1.symm⟩
    · exact Or.inl ⟨hmk1, rfl⟩
    · exact Or.inr ⟨rfl, hmk2.symm⟩
    · exact Or.inr ⟨hmk2, rfl⟩
  · intro hall
    rw [isAdmissibleArc_iff_card_eq_two_or_sameCycle_smoothingTurn]
    right
    rcases hall ⟦D.crossing c u⟧ ⟨u, rfl⟩ with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Quotient.exact h2.symm
    · exact absurd (Quotient.exact h1.symm)
        (not_sameCycle_statePerm_smoothingTurn_self D s (D.crossing c u))

/-! ### State-loop and circle-count characterizations under crossing flips -/

private theorem slotSmoothing_not_apply {β : Bool} {u : Fin 4} (hu : u = bif β then 1 else 0)
    (k : Fin 4) :
    slotSmoothing (!β) k = swap (slotSmoothing β u) (slotSmoothing β (u + 2))
      (swap u (u + 2) (slotSmoothing β k)) := by
  subst hu
  revert k
  cases β <;> simp only [Bool.not_false, Bool.not_true, slotSmoothing_true,
    slotSmoothing_false, Bool.cond_true, Bool.cond_false] <;> decide

private theorem smoothingTurn_flipCrossingState (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    D.smoothingTurn (D.smoothingChoice (flipCrossingState s c)) =
      swap (D.crossing c (slotSmoothing (D.smoothingChoice s c) (admissibleSlot D s c)))
          (D.crossing c (slotSmoothing (D.smoothingChoice s c) (admissibleSlot D s c + 2))) *
        swap (D.crossing c (admissibleSlot D s c)) (D.crossing c (admissibleSlot D s c + 2)) *
        D.smoothingTurn (D.smoothingChoice s) := by
  ext h
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨j, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
  simp only [← crossing_apply, Perm.mul_apply]
  have hturn (r : Fin n → Bool) : D.smoothingTurn (D.smoothingChoice r) (D.crossing j k) =
      D.crossing j (slotSmoothing (D.smoothingChoice r j) k) := by
    simp [crossing_apply]
  rw [hturn, hturn]
  by_cases hj : j = c
  · subst hj
    have hinj : Function.Injective (D.crossing j) :=
      fun k l hkl ↦ (D.crossing_eq_crossing_iff.mp hkl).2
    have hne_s : s j ≠ flipCrossingState s j j := by
      rw [flipCrossingState_same]
      cases s j <;> decide
    rw [D.smoothingChoice_eq_not_smoothingChoice hne_s,
      slotSmoothing_not_apply (admissibleSlot_def D s j), hinj.swap_apply, hinj.swap_apply]
  · have hne (l m : Fin 4) : D.crossing j l ≠ D.crossing c m :=
      fun hEq ↦ hj (D.crossing_eq_crossing_iff.mp hEq).1
    rw [swap_apply_of_ne_of_ne (hne _ _) (hne _ _), swap_apply_of_ne_of_ne (hne _ _) (hne _ _),
      D.smoothingChoice_eq_smoothingChoice (flipCrossingState_of_ne s hj)]

private theorem statePerm_flipCrossingState (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    D.statePerm (flipCrossingState s c) =
      swap (D.smoothingTurn (D.smoothingChoice s) (D.crossing c (admissibleSlot D s c)))
          (D.smoothingTurn (D.smoothingChoice s) (D.crossing c (admissibleSlot D s c + 2))) *
        (swap (D.crossing c (admissibleSlot D s c))
            (D.crossing c (admissibleSlot D s c + 2)) *
          D.statePerm s) := by
  have hσ (k : Fin 4) :
      D.smoothingTurn (D.smoothingChoice s) (D.crossing c k) =
        D.crossing c (slotSmoothing (D.smoothingChoice s c) k) := by
    simp [crossing_apply]
  rw [statePerm_def, statePerm_def, smoothingTurn_flipCrossingState, hσ, hσ, mul_assoc, mul_assoc]

/-- **Circle-count criterion for admissible connecting arcs**: the connecting arc at crossing `c`
in `D(s)` is admissible if and only if exactly one circle of `D(flipCrossingState s c)` passes
through `c`. -/
theorem isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_one (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) :
    IsAdmissibleArc D s c ↔ #(D.circlesAt (flipCrossingState s c) c) = 1 := by
  set t := flipCrossingState s c
  set u := admissibleSlot D s c
  set σ := D.smoothingTurn (D.smoothingChoice s)
  set π := D.statePerm s
  set x := D.crossing c u
  set y := D.crossing c (u + 2)
  have hxy : x ≠ y := fun h ↦ admissibleSlot_ne_add_two D s c (D.crossing_eq_crossing_iff.mp h).2
  have hσxy : σ x ≠ σ y := σ.injective.ne hxy
  have hπt : D.statePerm t = swap (σ x) (σ y) * (swap x y * π) :=
    statePerm_flipCrossingState D s c
  have hloops := stateLoopCount_add_card_circlesAt_flipCrossingState D s c
  have ht_pos : 0 < #(D.circlesAt t c) := (D.circlesAt_nonempty t c).card_pos
  constructor
  · rintro (hs2 | ⟨hs1, hnot⟩)
    · exact card_circlesAt_flipCrossingState_eq_one_of_eq_two hs2
    · have horb1 : orbitCount (swap x y * π) + 1 = orbitCount π :=
        orbitCount_swap_mul_add_one_of_not_sameCycle hnot
      have horb2 : orbitCount (swap (σ x) (σ y) * (swap x y * π)) ≤
          orbitCount (swap x y * π) + 1 := by
        have hstep := (swap (σ x) (σ y) * (swap x y * π)).orbitCount_le_orbitCount_swap_mul_add_one
          (σ x) (σ y)
        rwa [swap_mul_self_mul] at hstep
      have horb_le : orbitCount (D.statePerm t) ≤ orbitCount π := by
        rw [hπt]
        omega
      have hdiv_le : orbitCount (D.statePerm t) / 2 ≤ orbitCount π / 2 :=
        Nat.div_le_div_right horb_le
      have hloop_le : D.stateLoopCount t ≤ D.stateLoopCount s := by
        rw [stateLoopCount_def, stateLoopCount_def]
        exact Nat.add_le_add_right hdiv_le _
      change #(D.circlesAt t c) = 1
      change D.stateLoopCount s + #(D.circlesAt t c) =
        D.stateLoopCount t + #(D.circlesAt s c) at hloops
      omega
  · intro ht1
    have hs_pos : 0 < #(D.circlesAt s c) := (D.circlesAt_nonempty s c).card_pos
    have hs_le : #(D.circlesAt s c) ≤ 2 := D.card_circlesAt_le_two s c
    by_cases hs2 : #(D.circlesAt s c) = 2
    · exact Or.inl hs2
    · have hs1 : #(D.circlesAt s c) = 1 := by omega
      refine Or.inr ⟨hs1, fun hcyc ↦ ?_⟩
      have hcycσ : π.SameCycle (σ x) (σ y) :=
        (sameCycle_statePerm_smoothingTurn_iff D s).mpr hcyc
      have hfree : ¬ π.SameCycle x (σ x) :=
        not_sameCycle_statePerm_smoothingTurn_self D s x
      set π' := swap x y * π
      have horb' : orbitCount π' = orbitCount π + 1 := orbitCount_swap_mul_of_sameCycle hxy hcyc
      have hcyc' : π'.SameCycle (σ x) (σ y) := by
        have hback : π = swap x y * π' := (swap_mul_self_mul x y π).symm
        have hsplit : (swap x y * π').SameCycle x y := hback ▸ hcyc
        rcases (hback ▸ hcycσ : (swap x y * π').SameCycle (σ x) (σ y)).sameCycle_or_of_swap_mul
          with h | ⟨h | h, -⟩
        · exact h
        · exact absurd (hback ▸ hsplit.swap_mul_of_sameCycle h).symm hfree
        · exact absurd (hcyc.trans (hback ▸ hsplit.swap_mul_of_sameCycle h).symm) hfree
      have horbt : orbitCount (D.statePerm t) = orbitCount π + 2 := by
        rw [hπt, orbitCount_swap_mul_of_sameCycle hσxy hcyc', horb']
      change D.stateLoopCount s + #(D.circlesAt t c) =
        D.stateLoopCount t + #(D.circlesAt s c) at hloops
      rw [hs1, ht1, stateLoopCount_def, stateLoopCount_def, horbt] at hloops
      change orbitCount π / 2 + D.crossinglessComponentCount + 1 =
        (orbitCount π + 2) / 2 + D.crossinglessComponentCount + 1 at hloops
      omega

/-- **State-loop criterion for admissible connecting arcs**: the connecting arc at crossing `c`
in `D(s)` is admissible if and only if flipping the splice at `c` does not increase the number of
smoothed circles (`D.stateLoopCount (flipCrossingState s c) ≤ D.stateLoopCount s`). -/
theorem isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) :
    IsAdmissibleArc D s c ↔
      D.stateLoopCount (flipCrossingState s c) ≤ D.stateLoopCount s := by
  rw [isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_one]
  have hloops := stateLoopCount_add_card_circlesAt_flipCrossingState D s c
  have hs_pos : 0 < #(D.circlesAt s c) := (D.circlesAt_nonempty s c).card_pos
  have ht_pos : 0 < #(D.circlesAt (flipCrossingState s c) c) :=
    (D.circlesAt_nonempty (flipCrossingState s c) c).card_pos
  have ht_le : #(D.circlesAt (flipCrossingState s c) c) ≤ 2 :=
    D.card_circlesAt_le_two (flipCrossingState s c) c
  have hsum := card_circlesAt_add_card_circlesAt_flipCrossingState_le_three D s c
  omega

/-- When a single circle of `D(s)` passes through `c`, the connecting arc at `c` is admissible
if and only if flipping `c` preserves the number of smoothed circles. -/
theorem isAdmissibleArc_iff_stateLoopCount_flipCrossingState_eq {D : PDCode n}
    {s : Fin n → Bool} {c : Fin n} (hs : #(D.circlesAt s c) = 1) :
    IsAdmissibleArc D s c ↔
      D.stateLoopCount (flipCrossingState s c) = D.stateLoopCount s := by
  rw [isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_one]
  have hloops := stateLoopCount_add_card_circlesAt_flipCrossingState D s c
  have ht_pos : 0 < #(D.circlesAt (flipCrossingState s c) c) :=
    (D.circlesAt_nonempty (flipCrossingState s c) c).card_pos
  omega

/-- A connecting arc at `c` fails to be admissible in `D(s)` if and only if two distinct circles
of `D(flipCrossingState s c)` pass through `c`. -/
theorem not_isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_two (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) :
    ¬ IsAdmissibleArc D s c ↔ #(D.circlesAt (flipCrossingState s c) c) = 2 := by
  rw [isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_one]
  have ht_pos : 0 < #(D.circlesAt (flipCrossingState s c) c) :=
    (D.circlesAt_nonempty (flipCrossingState s c) c).card_pos
  have ht_le : #(D.circlesAt (flipCrossingState s c) c) ≤ 2 :=
    D.card_circlesAt_le_two (flipCrossingState s c) c
  omega

/-- A connecting arc at `c` fails to be admissible in `D(s)` if and only if flipping `c`
increases the smoothed circle count by `1`. -/
theorem not_isAdmissibleArc_iff_stateLoopCount_flipCrossingState_eq_add_one (D : PDCode n)
    (s : Fin n → Bool) (c : Fin n) :
    ¬ IsAdmissibleArc D s c ↔
      D.stateLoopCount (flipCrossingState s c) = D.stateLoopCount s + 1 := by
  rw [isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le]
  have hle := stateLoopCount_flipCrossingState_le_add_one D s c
  omega

/-- At every crossing `c`, the connecting arc is admissible in at least one of `s` and
`flipCrossingState s c`. -/
theorem isAdmissibleArc_or_isAdmissibleArc_flipCrossingState (D : PDCode n) (s : Fin n → Bool)
    (c : Fin n) :
    IsAdmissibleArc D s c ∨ IsAdmissibleArc D (flipCrossingState s c) c := by
  by_cases h : IsAdmissibleArc D s c
  · exact Or.inl h
  · exact Or.inr (IsAdmissibleArc.of_card_circlesAt_eq_two
      ((not_isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_two D s c).mp h))

/-! ### Symmetry, planarity, adequacy, and concrete benchmarks -/

/-- Mirror reflection negates the state in `IsAdmissibleArc`. -/
@[simp]
theorem isAdmissibleArc_mirror_iff (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    IsAdmissibleArc D.mirror s c ↔ IsAdmissibleArc D (fun i ↦ !s i) c := by
  rw [isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    stateLoopCount_mirror, stateLoopCount_mirror, flipCrossingState_not]

/-- Relabelling half-edges and crossings transports `IsAdmissibleArc` along `cross`. -/
@[simp]
theorem isAdmissibleArc_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (s : Fin m → Bool) (c : Fin m) :
    IsAdmissibleArc (D.relabel half cross) s c ↔
      IsAdmissibleArc D (s ∘ cross) (cross.symm c) := by
  rw [isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    stateLoopCount_relabel, stateLoopCount_relabel, flipCrossingState_comp_equiv]

/-- Rotating the starting slot at any crossing `i` preserves `IsAdmissibleArc`. -/
@[simp]
theorem isAdmissibleArc_rotateCrossing_iff (D : PDCode n) (i : Fin n) (s : Fin n → Bool)
    (c : Fin n) :
    IsAdmissibleArc (D.rotateCrossing i) s c ↔ IsAdmissibleArc D s c := by
  rw [isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    stateLoopCount_rotateCrossing, stateLoopCount_rotateCrossing]

/-- **Planar admissibility characterization**: for a planar PD-code `D`, no single-circle edge of
the resolution cube preserves the circle count, so `IsAdmissibleArc D s c` holds if and only if
two distinct circles of `D(s)` pass through `c`. -/
theorem IsPlanar.isAdmissibleArc_iff_card_circlesAt_eq_two {D : PDCode n} (hD : D.IsPlanar)
    (s : Fin n → Bool) (c : Fin n) :
    IsAdmissibleArc D s c ↔ #(D.circlesAt s c) = 2 := by
  rw [isAdmissibleArc_iff_card_circlesAt_flipCrossingState_eq_one]
  have hsum := hD.card_circlesAt_add_card_circlesAt_eq_three
    (t := flipCrossingState s c) (c := c)
    (fun _ hj ↦ (flipCrossingState_of_ne s hj).symm)
    (by rw [flipCrossingState_same]; cases s c <;> decide)
  omega

/-- Every crossing of a plus-adequate PD-code has an admissible connecting arc in the all-`A`
smoothing. -/
theorem IsPlusAdequate.isAdmissibleArc_true {D : PDCode n} (hD : D.IsPlusAdequate) (c : Fin n) :
    IsAdmissibleArc D (fun _ ↦ true) c :=
  IsAdmissibleArc.of_card_circlesAt_eq_two (isPlusAdequate_iff.mp hD c)

/-- Every crossing of a minus-adequate PD-code has an admissible connecting arc in the all-`B`
smoothing. -/
theorem IsMinusAdequate.isAdmissibleArc_false {D : PDCode n} (hD : D.IsMinusAdequate)
    (c : Fin n) :
    IsAdmissibleArc D (fun _ ↦ false) c :=
  IsAdmissibleArc.of_card_circlesAt_eq_two (isMinusAdequate_iff.mp hD c)

/-- A planar PD-code is plus-adequate if and only if every crossing has an admissible connecting
arc in the all-`A` smoothing. -/
theorem IsPlanar.isPlusAdequate_iff_forall_isAdmissibleArc {D : PDCode n} (hD : D.IsPlanar) :
    D.IsPlusAdequate ↔ ∀ c : Fin n, IsAdmissibleArc D (fun _ ↦ true) c := by
  simp_rw [isPlusAdequate_iff, IsPlanar.isAdmissibleArc_iff_card_circlesAt_eq_two hD]

/-- A planar PD-code is minus-adequate if and only if every crossing has an admissible connecting
arc in the all-`B` smoothing. -/
theorem IsPlanar.isMinusAdequate_iff_forall_isAdmissibleArc {D : PDCode n} (hD : D.IsPlanar) :
    D.IsMinusAdequate ↔ ∀ c : Fin n, IsAdmissibleArc D (fun _ ↦ false) c := by
  simp_rw [isMinusAdequate_iff, IsPlanar.isAdmissibleArc_iff_card_circlesAt_eq_two hD]

/-- The single crossing of `PDCode.kink` has an admissible connecting arc in the all-`A`
smoothing (`s_A = 2`, `s_B = 1`). -/
theorem isAdmissibleArc_kink_true : IsAdmissibleArc kink (fun _ ↦ true) 0 :=
  IsPlusAdequate.isAdmissibleArc_true isPlusAdequate_kink 0

/-- The single crossing of `PDCode.kink` does not have an admissible connecting arc in the all-`B`
smoothing (`s_B = 1 < 2 = s_A`). -/
theorem not_isAdmissibleArc_kink_false : ¬ IsAdmissibleArc kink (fun _ ↦ false) 0 := by
  rw [isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le]
  have hflip : flipCrossingState (fun _ : Fin 1 ↦ false) 0 = fun _ ↦ true := by
    funext i
    fin_cases i
    simp
  rw [hflip, stateLoopCount_kink_true, stateLoopCount_kink_false]
  decide

/-- Every crossing of the standard right-handed trefoil PD-code has an admissible connecting arc
in the all-`A` smoothing. -/
theorem isAdmissibleArc_rightHandedTrefoilPDCode_true (c : Fin 3) :
    IsAdmissibleArc rightHandedTrefoilPDCode.toPDCode (fun _ ↦ true) c :=
  IsPlusAdequate.isAdmissibleArc_true (isAdequate_iff.mp isAdequate_rightHandedTrefoilPDCode).1 c

/-- Every crossing of the standard right-handed trefoil PD-code has an admissible connecting arc
in the all-`B` smoothing. -/
theorem isAdmissibleArc_rightHandedTrefoilPDCode_false (c : Fin 3) :
    IsAdmissibleArc rightHandedTrefoilPDCode.toPDCode (fun _ ↦ false) c :=
  IsMinusAdequate.isAdmissibleArc_false (isAdequate_iff.mp isAdequate_rightHandedTrefoilPDCode).2 c

end AdmissibleArc

end Papers.arxiv_2101_05999
