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

public import PaperLib.KnotTheory.PDCode.Benchmarks
public import Papers.arxiv_2101_05999.PlanarVirtualization

import Mathlib.Tactic.FinCases

/-!
# Pseudo-Adequate and v-Pseudo-Adequate Diagrams and Exact Kauffman Span

Formalization of Sections 3 and 4 of Okamura–Sakai (`arXiv:2101.05999v2`), under standard Lean
axioms:

* `3_VAdequate.tex`, Definition `\ref{DefSemiAdequate}`, Remark 3.2, and Definition
  `\ref{def:v-adequate}`: `IsPseudoAdequate`,
  `isPlusAdequate_iff_forall_stateLoopCount_flipCrossingState_lt`,
  `isMinusAdequate_iff_forall_stateLoopCount_flipCrossingState_lt`,
  `isAdequate_iff_forall_stateLoopCount_flipCrossingState_lt`, relabel-invariant
  `IsVPseudoAdequate` and `IsVAdequate` (`isVPseudoAdequate_relabel_iff`,
  `isVAdequate_relabel_iff`), and the planar equivalence between pseudo-adequacy and adequacy.
* `4-1_spanAdequate.tex`, Theorem `\ref{Atom_SpanPseudoAdequate}`: equality in the refined
  Kauffman–Murasugi–Thistlethwaite inequality for pseudo-adequate diagrams (`0 < D.componentCount`).
* `4-1_spanAdequate.tex` / `4-2_spanVadequate.tex`, Theorem `\ref{Atom_SpanVadequate}`: equality
  in the refined KMT inequality for v-pseudo-adequate diagrams whose virtual-circle connecting arcs
  are admissible.
* `4-1_spanAdequate.tex`, Corollary `\ref{CorClassicalVAdequate}` and Remark 4.5
  (`\cite{Kishino00}`): any v-adequate diagram obtained by virtualizing one crossing of a planar
  adequate (or reduced alternating) diagram satisfies `D'.kauffmanSpread = D.kauffmanSpread + 6`
  (explicitly refuting the sign slip `- 6` via `not_kauffmanSpread_virtualizeCrossing_sub_six`),
  satisfies Kishino's exact span formula
  `kauffmanSpread_virtualizeCrossing_of_isAlternating_of_isReduced`, and cannot represent a
  classical link (`not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate`,
  `not_isClassicalLink_of_eq_relabel_virtualizeCrossing`), witnessed concretely on the Hopf link
  (`hopfLinkPDCode`, `8 = 2 + 6`) and right-handed trefoil (`rightHandedTrefoilPDCode`,
  `12 = 6 + 6`).
-/

public section

open scoped Finset LaurentPolynomial

namespace Papers.arxiv_2101_05999

open Equiv Finset LaurentPolynomial PaperLib.LaurentPolynomial TauCeti TauCeti.PDCode

section Definitions

variable {n m : ℕ}

/-- **Pseudo-adequate diagram**: a link diagram `D : PDCode n` such that flipping any single
crossing from the all-`A` state does not increase the circle count relative to `D(s_A)`, and
flipping any single crossing from the all-`B` state does not increase the circle count relative to
`D(s_B)`. -/
def IsPseudoAdequate (D : PDCode n) : Prop :=
  (∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) ∧
    (∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount)

/-- Definitional equality for `IsPseudoAdequate`. -/
theorem isPseudoAdequate_def (D : PDCode n) :
    IsPseudoAdequate D =
      ((∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) ∧
        (∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount)) :=
  (rfl)

/-- Unfolding equivalence for `IsPseudoAdequate`. -/
theorem isPseudoAdequate_iff {D : PDCode n} :
    IsPseudoAdequate D ↔
      (∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) ∧
        (∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount) :=
  Iff.rfl

/-- Decidability of `IsPseudoAdequate`. -/
noncomputable local instance instDecidableIsPseudoAdequate (D : PDCode n) :
    Decidable (IsPseudoAdequate D) :=
  inferInstanceAs (Decidable
    ((∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) ∧
      (∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount)))

/-- A link diagram is pseudo-adequate if and only if every connecting arc in both `D(s_A)` and
`D(s_B)` is admissible. -/
theorem isPseudoAdequate_iff_forall_isAdmissibleArc (D : PDCode n) :
    IsPseudoAdequate D ↔
      (∀ c : Fin n, IsAdmissibleArc D (fun _ ↦ true) c) ∧
        (∀ c : Fin n, IsAdmissibleArc D (fun _ ↦ false) c) := by
  simp_rw [isPseudoAdequate_iff, isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le,
    PDCode.allALoopCount_def, PDCode.allBLoopCount_def]

/-- Every crossing-free link diagram is vacuously pseudo-adequate. -/
@[simp]
theorem isPseudoAdequate_of_zero (D : PDCode 0) : IsPseudoAdequate D :=
  ⟨fun c ↦ c.elim0, fun c ↦ c.elim0⟩

/-- Mirror reflection preserves and reflects pseudo-adequacy. -/
@[simp]
theorem isPseudoAdequate_mirror_iff (D : PDCode n) :
    IsPseudoAdequate D.mirror ↔ IsPseudoAdequate D := by
  simp only [isPseudoAdequate_iff_forall_isAdmissibleArc, isAdmissibleArc_mirror_iff,
    Bool.not_true, Bool.not_false, and_comm]

/-- Relabelling half-edges and crossings preserves and reflects pseudo-adequacy. -/
@[simp]
theorem isPseudoAdequate_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    IsPseudoAdequate (D.relabel half cross) ↔ IsPseudoAdequate D := by
  simp only [isPseudoAdequate_iff_forall_isAdmissibleArc, isAdmissibleArc_relabel_iff,
    Function.comp_def]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨fun c ↦ by simpa using hA (cross c), fun c ↦ by simpa using hB (cross c)⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun c ↦ hA (cross.symm c), fun c ↦ hB (cross.symm c)⟩⟩

/-- Rotating the starting slot of a crossing preserves and reflects pseudo-adequacy. -/
@[simp]
theorem isPseudoAdequate_rotateCrossing_iff (D : PDCode n) (i : Fin n) :
    IsPseudoAdequate (D.rotateCrossing i) ↔ IsPseudoAdequate D := by
  simp only [isPseudoAdequate_iff_forall_isAdmissibleArc, isAdmissibleArc_rotateCrossing_iff]

/-- Every adequate diagram is pseudo-adequate. -/
theorem IsAdequate.isPseudoAdequate {D : PDCode n} (hD : D.IsAdequate) : IsPseudoAdequate D := by
  rw [isPseudoAdequate_iff_forall_isAdmissibleArc]
  have h := PDCode.isAdequate_iff.mp hD
  exact ⟨IsPlusAdequate.isAdmissibleArc_true h.1, IsMinusAdequate.isAdmissibleArc_false h.2⟩

/-- For planar diagrams, pseudo-adequacy coincides with adequacy. -/
theorem IsPlanar.isPseudoAdequate_iff_isAdequate {D : PDCode n} (hD : D.IsPlanar) :
    IsPseudoAdequate D ↔ D.IsAdequate := by
  rw [isPseudoAdequate_iff_forall_isAdmissibleArc, PDCode.isAdequate_iff,
    IsPlanar.isPlusAdequate_iff_forall_isAdmissibleArc hD,
    IsPlanar.isMinusAdequate_iff_forall_isAdmissibleArc hD]

private theorem card_circlesAt_eq_two_iff_stateLoopCount_flipCrossingState_lt
    (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    #(D.circlesAt s c) = 2 ↔
      D.stateLoopCount (flipCrossingState s c) < D.stateLoopCount s := by
  have hbal := stateLoopCount_add_card_circlesAt_flipCrossingState D s c
  have hs_pos : 0 < #(D.circlesAt s c) := (D.circlesAt_nonempty s c).card_pos
  have hs_le : #(D.circlesAt s c) ≤ 2 := D.card_circlesAt_le_two s c
  have hf_pos : 0 < #(D.circlesAt (flipCrossingState s c) c) :=
    (D.circlesAt_nonempty (flipCrossingState s c) c).card_pos
  have hf_le : #(D.circlesAt (flipCrossingState s c) c) ≤ 2 :=
    D.card_circlesAt_le_two (flipCrossingState s c) c
  constructor
  · intro hc2
    have hf1 := card_circlesAt_flipCrossingState_eq_one_of_eq_two hc2
    omega
  · intro hlt
    omega

/-- **Remark 3.2 (`3_VAdequate.tex`, A-adequacy)**: a diagram `D` is plus-adequate (`A`-adequate)
if and only if flipping any single crossing from the all-`A` state strictly decreases the
number of smoothed circles. -/
theorem isPlusAdequate_iff_forall_stateLoopCount_flipCrossingState_lt (D : PDCode n) :
    D.IsPlusAdequate ↔
      ∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) < D.allALoopCount := by
  rw [PDCode.isPlusAdequate_iff, PDCode.allALoopCount_def]
  exact forall_congr' fun c ↦
    card_circlesAt_eq_two_iff_stateLoopCount_flipCrossingState_lt D (fun _ ↦ true) c

/-- **Remark 3.2 (`3_VAdequate.tex`, B-adequacy)**: a diagram `D` is minus-adequate (`B`-adequate)
if and only if flipping any single crossing from the all-`B` state strictly decreases the
number of smoothed circles. -/
theorem isMinusAdequate_iff_forall_stateLoopCount_flipCrossingState_lt (D : PDCode n) :
    D.IsMinusAdequate ↔
      ∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) < D.allBLoopCount := by
  rw [PDCode.isMinusAdequate_iff, PDCode.allBLoopCount_def]
  exact forall_congr' fun c ↦
    card_circlesAt_eq_two_iff_stateLoopCount_flipCrossingState_lt D (fun _ ↦ false) c

/-- **Remark 3.2 (`3_VAdequate.tex`, adequacy)**: a diagram `D` is adequate if and only if
flipping any single crossing from `s_A` strictly decreases `s_A(D)` and flipping any single
crossing from `s_B` strictly decreases `s_B(D)`. -/
theorem isAdequate_iff_forall_stateLoopCount_flipCrossingState_lt (D : PDCode n) :
    D.IsAdequate ↔
      (∀ c : Fin n,
        D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) < D.allALoopCount) ∧
      (∀ c : Fin n,
        D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) < D.allBLoopCount) := by
  rw [PDCode.isAdequate_iff, isPlusAdequate_iff_forall_stateLoopCount_flipCrossingState_lt,
    isMinusAdequate_iff_forall_stateLoopCount_flipCrossingState_lt]

/-- **v-pseudo-adequate diagram**: obtained from a pseudo-adequate diagram `D' : PDCode (n + 1)`
by virtualizing one real crossing `p` (up to diagram isomorphism `relabel`). -/
def IsVPseudoAdequate (D : PDCode n) : Prop :=
  ∃ (D' : PDCode (n + 1)) (p : Fin (n + 1))
    (half : Fin (4 * n) ≃ Fin (4 * n)) (cross : Fin n ≃ Fin n),
    IsPseudoAdequate D' ∧ D = (virtualizeCrossing D' p).relabel half cross

/-- Definitional equality for `IsVPseudoAdequate`. -/
theorem isVPseudoAdequate_def (D : PDCode n) :
    IsVPseudoAdequate D =
      (∃ (D' : PDCode (n + 1)) (p : Fin (n + 1))
        (half : Fin (4 * n) ≃ Fin (4 * n)) (cross : Fin n ≃ Fin n),
        IsPseudoAdequate D' ∧ D = (virtualizeCrossing D' p).relabel half cross) :=
  (rfl)

/-- **v-adequate diagram**: obtained from an adequate diagram `D' : PDCode (n + 1)` by
virtualizing one real crossing `p` (up to diagram isomorphism `relabel`). -/
def IsVAdequate (D : PDCode n) : Prop :=
  ∃ (D' : PDCode (n + 1)) (p : Fin (n + 1))
    (half : Fin (4 * n) ≃ Fin (4 * n)) (cross : Fin n ≃ Fin n),
    D'.IsAdequate ∧ D = (virtualizeCrossing D' p).relabel half cross

/-- Definitional equality for `IsVAdequate`. -/
theorem isVAdequate_def (D : PDCode n) :
    IsVAdequate D =
      (∃ (D' : PDCode (n + 1)) (p : Fin (n + 1))
        (half : Fin (4 * n) ≃ Fin (4 * n)) (cross : Fin n ≃ Fin n),
        D'.IsAdequate ∧ D = (virtualizeCrossing D' p).relabel half cross) :=
  (rfl)

/-- Every v-adequate diagram is v-pseudo-adequate. -/
theorem IsVAdequate.isVPseudoAdequate {D : PDCode n} (hD : IsVAdequate D) :
    IsVPseudoAdequate D :=
  let ⟨D', p, half, cross, hAd, hEq⟩ := hD
  ⟨D', p, half, cross, IsAdequate.isPseudoAdequate hAd, hEq⟩

/-- Any diagram obtained directly as `virtualizeCrossing D' p` from a pseudo-adequate diagram `D'`
is v-pseudo-adequate. -/
theorem isVPseudoAdequate_of_eq_virtualizeCrossing {D' : PDCode (n + 1)}
    (hD' : IsPseudoAdequate D') (p : Fin (n + 1)) :
    IsVPseudoAdequate (virtualizeCrossing D' p) :=
  ⟨D', p, Equiv.refl _, Equiv.refl _, hD', (PDCode.relabel_refl _).symm⟩

/-- Any diagram obtained directly as `virtualizeCrossing D' p` from an adequate diagram `D'` is
v-adequate. -/
theorem isVAdequate_of_eq_virtualizeCrossing {D' : PDCode (n + 1)} (hD' : D'.IsAdequate)
    (p : Fin (n + 1)) :
    IsVAdequate (virtualizeCrossing D' p) :=
  ⟨D', p, Equiv.refl _, Equiv.refl _, hD', (PDCode.relabel_refl _).symm⟩

/-- Relabelling half-edges and crossings preserves and reflects v-pseudo-adequacy. -/
@[simp]
theorem isVPseudoAdequate_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    IsVPseudoAdequate (D.relabel half cross) ↔ IsVPseudoAdequate D := by
  obtain rfl : n = m := by simpa using Fintype.card_congr cross
  constructor
  · rintro ⟨D', p, half', cross', hD', hEq⟩
    refine ⟨D', p, half'.trans half.symm, cross'.trans cross.symm, hD', ?_⟩
    rw [← PDCode.relabel_relabel, ← hEq, PDCode.relabel_relabel, Equiv.self_trans_symm,
      Equiv.self_trans_symm, PDCode.relabel_refl]
  · rintro ⟨D', p, half', cross', hD', rfl⟩
    exact ⟨D', p, half'.trans half, cross'.trans cross, hD',
      PDCode.relabel_relabel _ _ _ _ _⟩

/-- Relabelling half-edges and crossings preserves and reflects v-adequacy. -/
@[simp]
theorem isVAdequate_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    IsVAdequate (D.relabel half cross) ↔ IsVAdequate D := by
  obtain rfl : n = m := by simpa using Fintype.card_congr cross
  constructor
  · rintro ⟨D', p, half', cross', hD', hEq⟩
    refine ⟨D', p, half'.trans half.symm, cross'.trans cross.symm, hD', ?_⟩
    rw [← PDCode.relabel_relabel, ← hEq, PDCode.relabel_relabel, Equiv.self_trans_symm,
      Equiv.self_trans_symm, PDCode.relabel_refl]
  · rintro ⟨D', p, half', cross', hD', rfl⟩
    exact ⟨D', p, half'.trans half, cross'.trans cross, hD',
      PDCode.relabel_relabel _ _ _ _ _⟩

end Definitions

section SpanPseudoAdequate

variable {n : ℕ}

/-- When every single-crossing flip from `s_A` preserves or decreases the circle count (for
instance when `D` is pseudo-adequate), the leading coefficient of `D.intKauffmanBracket` at
`n + 2 * (s_A(D) - 1)` is `(-1) ^ (s_A(D) - 1) ≠ 0`. -/
theorem coeff_intKauffmanBracket_max_of_allA_flips {D : PDCode n} (hc : 0 < D.componentCount)
    (hA : ∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) :
    D.intKauffmanBracket.coeff ((n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1)) =
      (-1 : ℤ) ^ (D.allALoopCount - 1) := by
  let M : ℤ := (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1)
  have hM_eq : maxExp (stateTerm D (fun _ ↦ true)) = M :=
    (maxExp_stateTerm_true hc).trans (by dsimp [M]; ring)
  rw [intKauffmanBracket_eq_sum_stateTerm, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single (fun _ : Fin n ↦ true)]
  · have hfilt : (univ.filter fun _ : Fin n ↦ true = false) = ∅ := by ext; simp
    have hcoeff := coeff_stateTerm_max hc (fun _ ↦ true)
    rw [hfilt, card_empty, Nat.cast_zero, mul_zero, sub_zero, ← PDCode.allALoopCount_def] at hcoeff
    exact hcoeff
  · intro s _ hs
    let S : Finset (Fin n) := univ.filter fun j : Fin n ↦ s j = false
    have hs_eq : s = allAFlipState S := by
      funext j
      cases hj : s j <;> simp [S, hj]
    have hS_ne : S.Nonempty := by
      obtain ⟨c, hsc⟩ := Function.ne_iff.mp hs
      exact ⟨c, mem_filter.mpr ⟨mem_univ c, Bool.eq_false_iff.mpr hsc⟩⟩
    have hlt := maxExp_stateTerm_allAFlipState_lt hc hS_ne hA
    rw [hM_eq] at hlt
    rw [hs_eq]
    exact coeff_eq_zero_of_maxExp_lt (stateTerm D (allAFlipState S)) hlt
  · intro hmem
    exact absurd (mem_univ _) hmem

/-- Exact maximum Kauffman bracket exponent of a pseudo-adequate diagram with
`0 < D.componentCount`: $\overline{\deg}\langle D \rangle = c(D) + 2(\sharp D(s_A) - 1)$. -/
theorem IsPseudoAdequate.kauffmanMaxExp_eq {D : PDCode n} (hD : IsPseudoAdequate D)
    (hc : 0 < D.componentCount) :
    D.kauffmanMaxExp = (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) := by
  have hcoeff := coeff_intKauffmanBracket_max_of_allA_flips hc hD.1
  have hne : D.intKauffmanBracket ≠ 0 := fun h0 ↦
    pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0) (hcoeff.symm.trans (by simp [h0]))
  rw [PDCode.kauffmanMaxExp_def]
  exact (maxExp_eq_iff hne _).mpr
    ⟨hcoeff.trans_ne (pow_ne_zero _ (by decide)),
      fun _ hgt ↦ PDCode.coeff_intKauffmanBracket_eq_zero_of_gt hc hgt⟩

/-- Exact minimum Kauffman bracket exponent of a pseudo-adequate diagram with
`0 < D.componentCount`: $\underline{\deg}\langle D \rangle = -c(D) - 2(\sharp D(s_B) - 1)$. -/
theorem IsPseudoAdequate.kauffmanMinExp_eq {D : PDCode n} (hD : IsPseudoAdequate D)
    (hc : 0 < D.componentCount) :
    D.kauffmanMinExp = -(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1) := by
  have hm : IsPseudoAdequate D.mirror := (isPseudoAdequate_mirror_iff D).mpr hD
  have hmax := hm.kauffmanMaxExp_eq (by simpa using hc)
  rw [PDCode.kauffmanMaxExp_mirror, PDCode.allALoopCount_mirror] at hmax
  omega

/-- Exact Kauffman bracket span of a pseudo-adequate diagram with `0 < D.componentCount` in terms
of its extremal loop counts:
`D.kauffmanSpread = 2 * c(D) + 2 * (s_A(D) + s_B(D) - 2)`. -/
theorem IsPseudoAdequate.kauffmanSpread_eq {D : PDCode n} (hD : IsPseudoAdequate D)
    (hc : 0 < D.componentCount) :
    D.kauffmanSpread = 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) := by
  have hA : 1 ≤ D.allALoopCount := by
    rw [PDCode.allALoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  have hB : 1 ≤ D.allBLoopCount := by
    rw [PDCode.allBLoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  exact Int.ofNat_inj.mp (by
    rw [PDCode.natCast_kauffmanSpread, hD.kauffmanMaxExp_eq hc, hD.kauffmanMinExp_eq hc]
    omega)

/-- Equality in the refined Kauffman–Murasugi–Thistlethwaite inequality for pseudo-adequate
diagrams (`0 < D.componentCount`):
$\mathrm{span}\langle D \rangle = 4 c(D) + 2(\chi(D) - 2)$. -/
theorem IsPseudoAdequate.kauffmanSpread_eq_turaevBound {D : PDCode n} (hD : IsPseudoAdequate D)
    (hc : 0 < D.componentCount) :
    (D.kauffmanSpread : ℤ) = 4 * (n : ℤ) + 2 * (turaevEulerChar D - 2) := by
  rw [PDCode.natCast_kauffmanSpread, hD.kauffmanMaxExp_eq hc, hD.kauffmanMinExp_eq hc,
    turaevEulerChar_eq]
  ring

end SpanPseudoAdequate

section SpanVadequate

variable {n : ℕ}

/-- A virtualization `(virtualizeCrossing D' p)` of a pseudo-adequate diagram `D'` is itself
pseudo-adequate provided every single-circle connecting arc whose endpoints lie on a smoothed circle
meeting the virtualized crossing `p` (in `s_A` and in `s_B`) is admissible. -/
theorem isPseudoAdequate_virtualizeCrossing_of_forall_mem_virtualCrossingCircles
    {D' : PDCode (n + 1)} (hD' : IsPseudoAdequate D') (p : Fin (n + 1))
    (hA : ∀ C ∈ virtualCrossingCircles D' p (fun _ ↦ true), ∀ c : Fin n,
      (virtualizeCrossing D' p).circlesAt (fun _ ↦ true) c = {C} →
        IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ true) c)
    (hB : ∀ C ∈ virtualCrossingCircles D' p (fun _ ↦ false), ∀ c : Fin n,
      (virtualizeCrossing D' p).circlesAt (fun _ ↦ false) c = {C} →
        IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ false) c) :
    IsPseudoAdequate (virtualizeCrossing D' p) := by
  set D := virtualizeCrossing D' p
  have hD'_adm := (isPseudoAdequate_iff_forall_isAdmissibleArc D').mp hD'
  have step (b : Bool)
      (hC : ∀ C ∈ virtualCrossingCircles D' p (fun _ ↦ b), ∀ c : Fin n,
        D.circlesAt (fun _ ↦ b) c = {C} → IsAdmissibleArc D (fun _ ↦ b) c)
      (hadm' : ∀ j : Fin (n + 1), IsAdmissibleArc D' (fun _ ↦ b) j)
      (c : Fin n) : IsAdmissibleArc D (fun _ ↦ b) c := by
    have hc_pos : 0 < #(D.circlesAt (fun _ ↦ b) c) :=
      (D.circlesAt_nonempty (fun _ ↦ b) c).card_pos
    have hc_le : #(D.circlesAt (fun _ ↦ b) c) ≤ 2 := D.card_circlesAt_le_two (fun _ ↦ b) c
    by_cases hc2 : #(D.circlesAt (fun _ ↦ b) c) = 2
    · exact IsAdmissibleArc.of_card_circlesAt_eq_two hc2
    · have hc1 : #(D.circlesAt (fun _ ↦ b) c) = 1 := by omega
      obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp hc1
      by_cases hmem : C ∈ virtualCrossingCircles D' p (fun _ ↦ b)
      · exact hC C hmem c hC_eq
      · refine isAdmissibleArc_virtualizeCrossing_of_not_mem_virtualCrossingCircles
          D' p b (fun _ ↦ b) c ⟨C, hC_eq ▸ Finset.mem_singleton_self C, hmem⟩ ?_
        have hconst : p.insertNth (α := fun _ ↦ Bool) b (fun _ : Fin n ↦ b) = fun _ ↦ b := by
          funext i
          refine Fin.succAboveCases p ?_ ?_ i <;> simp
        rw [hconst]
        exact hadm' (p.succAbove c)
  rw [isPseudoAdequate_iff_forall_isAdmissibleArc]
  exact ⟨step true hA hD'_adm.1, step false hB hD'_adm.2⟩

/-- Equality in the refined Kauffman–Murasugi–Thistlethwaite inequality for v-pseudo-adequate
diagrams: if `D = virtualizeCrossing D' p` with `D'` pseudo-adequate and all single-circle
connecting arcs on the virtual-crossing circles in `D(s_A)` and `D(s_B)` are admissible, then
$\mathrm{span}\langle D \rangle = 4 c(D) + 2(\chi(D) - 2)$. -/
theorem kauffmanSpread_virtualizeCrossing_eq_turaevBound
    {D' : PDCode (n + 1)} (hD' : IsPseudoAdequate D') (p : Fin (n + 1))
    (hA : ∀ C ∈ virtualCrossingCircles D' p (fun _ ↦ true), ∀ c : Fin n,
      (virtualizeCrossing D' p).circlesAt (fun _ ↦ true) c = {C} →
        IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ true) c)
    (hB : ∀ C ∈ virtualCrossingCircles D' p (fun _ ↦ false), ∀ c : Fin n,
      (virtualizeCrossing D' p).circlesAt (fun _ ↦ false) c = {C} →
        IsAdmissibleArc (virtualizeCrossing D' p) (fun _ ↦ false) c) :
    ((virtualizeCrossing D' p).kauffmanSpread : ℤ) =
      4 * (n : ℤ) + 2 * (turaevEulerChar (virtualizeCrossing D' p) - 2) :=
  (isPseudoAdequate_virtualizeCrossing_of_forall_mem_virtualCrossingCircles hD' p hA
    hB).kauffmanSpread_eq_turaevBound (componentCount_pos_virtualizeCrossing D' p)

end SpanVadequate

section ClassicalCorollary

variable {n : ℕ}

/-- Every virtualization `(virtualizeCrossing D' p)` of a planar adequate diagram `D'` is
pseudo-adequate. -/
theorem isPseudoAdequate_virtualizeCrossing_of_isPlanar_of_isAdequate
    {D' : PDCode (n + 1)} (hPl : D'.IsPlanar) (hAd : D'.IsAdequate) (p : Fin (n + 1)) :
    IsPseudoAdequate (virtualizeCrossing D' p) := by
  have h := PDCode.isAdequate_iff.mp hAd
  rw [isPseudoAdequate_iff_forall_isAdmissibleArc]
  exact ⟨fun c ↦ IsPlanar.isAdmissibleArc_virtualizeCrossing_true hPl h.1 p c,
    fun c ↦ IsPlanar.isAdmissibleArc_virtualizeCrossing_false hPl h.2 p c⟩

/-- **Repaired span relation for virtualizations of planar adequate diagrams**: if `D'` is a
planar adequate diagram with `n + 1` crossings and `D = virtualizeCrossing D' p` (`n` real
crossings), then `D'.kauffmanSpread = D.kauffmanSpread + 6` (correcting the `- 6` sign error in
`arXiv:2101.05999v2`). -/
theorem kauffmanSpread_virtualizeCrossing_add_six
    {D' : PDCode (n + 1)} (hPl : D'.IsPlanar) (hAd : D'.IsAdequate) (p : Fin (n + 1)) :
    D'.kauffmanSpread = (virtualizeCrossing D' p).kauffmanSpread + 6 := by
  set D := virtualizeCrossing D' p
  have hc' : 0 < D'.componentCount := D'.componentCount_pos (Nat.succ_ne_zero n)
  have hc : 0 < D.componentCount := componentCount_pos_virtualizeCrossing D' p
  have hsp' : D'.kauffmanSpread =
      2 * (n + 1) + 2 * (D'.allALoopCount + D'.allBLoopCount - 2) :=
    hAd.kauffmanSpread_eq hc'
  have hpa : IsPseudoAdequate D :=
    isPseudoAdequate_virtualizeCrossing_of_isPlanar_of_isAdequate hPl hAd p
  have hsp : D.kauffmanSpread = 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) :=
    hpa.kauffmanSpread_eq hc
  have h := PDCode.isAdequate_iff.mp hAd
  have hA : D.allALoopCount + 1 = D'.allALoopCount :=
    IsPlusAdequate.allALoopCount_virtualizeCrossing_add_one h.1 p
  have hB : D.allBLoopCount + 1 = D'.allBLoopCount :=
    IsMinusAdequate.allBLoopCount_virtualizeCrossing_add_one h.2 p
  have h1A : 1 ≤ D.allALoopCount := by
    rw [PDCode.allALoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  have h1B : 1 ≤ D.allBLoopCount := by
    rw [PDCode.allBLoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  omega

/-- Any v-adequate diagram obtained by virtualizing one real crossing of a planar adequate diagram
does not represent any classical link. -/
theorem not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate
    {D' : PDCode (n + 1)} (hPl : D'.IsPlanar) (hAd : D'.IsAdequate) (p : Fin (n + 1)) :
    ¬ IsClassicalLink (virtualizeCrossing D' p) := by
  intro hCl
  have hdvd : 4 ∣ (virtualizeCrossing D' p).kauffmanSpread := hCl.four_dvd_kauffmanSpread
  have hdvd' : 4 ∣ D'.kauffmanSpread := four_dvd_kauffmanSpread_of_isPlanar hPl
  have hadd := kauffmanSpread_virtualizeCrossing_add_six hPl hAd p
  omega

/-- Any diagram obtained by virtualizing one real crossing of a planar adequate diagram and
relabelling half-edges and crossings does not represent any classical link. -/
theorem not_isClassicalLink_of_eq_relabel_virtualizeCrossing {D : PDCode n}
    {D' : PDCode (n + 1)} (hPl : D'.IsPlanar) (hAd : D'.IsAdequate) (p : Fin (n + 1))
    (half : Fin (4 * n) ≃ Fin (4 * n)) (cross : Fin n ≃ Fin n)
    (hEq : D = (virtualizeCrossing D' p).relabel half cross) :
    ¬ IsClassicalLink D := by
  subst hEq
  have hveq : VirtualEquiv (virtualizeCrossing D' p)
      ((virtualizeCrossing D' p).relabel half cross) :=
    (virtualEquiv_def _ _).mpr
      (Relation.EqvGen.rel _ _ (IsVirtualMove.relabel (virtualizeCrossing D' p) half cross))
  rw [← hveq.isClassicalLink_iff]
  exact not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate hPl hAd p

/-- Any diagram obtained by virtualizing one real crossing of a planar alternating reduced
diagram does not represent any classical link (generalizing Kishino's span criterion). -/
theorem not_isClassicalLink_virtualizeCrossing_of_isAlternating_of_isReduced
    {D' : PDCode (n + 1)} (hPl : D'.IsPlanar) (hAlt : D'.IsAlternating) (hRed : D'.IsReduced)
    (p : Fin (n + 1)) :
    ¬ IsClassicalLink (virtualizeCrossing D' p) :=
  not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate hPl
    (hAlt.isAdequate_iff_isReduced.mpr hRed) p

/-- **Kishino's span formula** (`4-1_spanAdequate.tex`, Remark 4.5, `\cite{Kishino00}`): if
`D' : PDCode (n + 1)` is a connected, crossingless-free, planar, alternating, reduced diagram
and `D = virtualizeCrossing D' p`, then `D.kauffmanSpread = 4 * n - 2` (and in `ℤ`,
`(D.kauffmanSpread : ℤ) = 4 * (n : ℤ) - 2`). -/
theorem kauffmanSpread_virtualizeCrossing_of_isAlternating_of_isReduced
    {D' : PDCode (n + 1)} (hPl : D'.IsPlanar) (hAlt : D'.IsAlternating) (hRed : D'.IsReduced)
    (hc₀ : D'.crossinglessComponentCount = 0)
    (hConn : Nat.card D'.toPermutationTriple.MonodromyOrbit ≤ 1) (p : Fin (n + 1)) :
    (virtualizeCrossing D' p).kauffmanSpread + 2 = 4 * n ∧
      ((virtualizeCrossing D' p).kauffmanSpread : ℤ) = 4 * (n : ℤ) - 2 := by
  have hsp' : D'.kauffmanSpread = 4 * (n + 1) :=
    hAlt.kauffmanSpread_eq_four_mul hRed hPl hc₀ hConn
  have hadd := kauffmanSpread_virtualizeCrossing_add_six hPl
    (hAlt.isAdequate_iff_isReduced.mpr hRed) p
  omega

/-- Explicit disproof of the sign-slipped identity `span⟨D'⟩ = span⟨D⟩ - 6` printed in the proof
of Corollary `\ref{CorClassicalVAdequate}` (`4-1_spanAdequate.tex`, lines 79–83,
`arXiv:2101.05999v2`), witnessed by `hopfLinkPDCode` (`8 ≠ 2 - 6`). -/
theorem not_kauffmanSpread_virtualizeCrossing_sub_six :
    ¬ ∀ (n : ℕ) (D' : PDCode (n + 1)) (p : Fin (n + 1)),
      D'.IsPlanar → D'.IsAdequate →
        (D'.kauffmanSpread : ℤ) = ((virtualizeCrossing D' p).kauffmanSpread : ℤ) - 6 := by
  intro h
  have hPl := OrientedPDCode.isPlanar_hopfLinkPDCode
  have hAd := OrientedPDCode.isAdequate_hopfLinkPDCode
  have hsp' := OrientedPDCode.kauffmanSpread_hopfLinkPDCode
  have hadd := kauffmanSpread_virtualizeCrossing_add_six hPl hAd 1
  have hsub := h 1 OrientedPDCode.hopfLinkPDCode.toPDCode 1 hPl hAd
  omega

/-- Virtualizing crossing `1` of the positive Hopf link (`hopfLinkPDCode`) yields a non-classical
v-adequate diagram with Kauffman spread `2`, directly witnessing `hopfLinkPDCode.kauffmanSpread = 8`
vs `2 + 6` (and refuting `8 = 2 - 6`). -/
theorem virtualizeCrossing_hopfLinkPDCode_not_classical :
    let D' := OrientedPDCode.hopfLinkPDCode.toPDCode
    let D := virtualizeCrossing D' 1
    IsVAdequate D ∧ IsPseudoAdequate D ∧ ¬ IsClassicalLink D ∧
      D.kauffmanSpread = 2 ∧ D'.kauffmanSpread = 8 := by
  have hPl := OrientedPDCode.isPlanar_hopfLinkPDCode
  have hAd := OrientedPDCode.isAdequate_hopfLinkPDCode
  have hsp' := OrientedPDCode.kauffmanSpread_hopfLinkPDCode
  have hadd := kauffmanSpread_virtualizeCrossing_add_six hPl hAd 1
  refine ⟨isVAdequate_of_eq_virtualizeCrossing hAd 1,
    isPseudoAdequate_virtualizeCrossing_of_isPlanar_of_isAdequate hPl hAd 1,
    not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate hPl hAd 1,
    by omega, hsp'⟩

/-- Virtualizing crossing `0` of the right-handed trefoil (`rightHandedTrefoilPDCode`) yields a
non-classical v-adequate diagram with Kauffman spread `6` (`12 = 6 + 6`). -/
theorem virtualizeCrossing_rightHandedTrefoilPDCode_not_classical :
    let D' := rightHandedTrefoilPDCode.toPDCode
    let D := virtualizeCrossing D' 0
    IsVAdequate D ∧ IsPseudoAdequate D ∧ ¬ IsClassicalLink D ∧
      D.kauffmanSpread = 6 ∧ D'.kauffmanSpread = 12 := by
  have hPl := isPlanar_rightHandedTrefoilPDCode
  have hAd := isAdequate_rightHandedTrefoilPDCode
  have hsp' : rightHandedTrefoilPDCode.toPDCode.kauffmanSpread = 12 := by
    have h := rightHandedTrefoilPDCode.kauffmanSpread_toPDCode
    rw [OrientedPDCode.jonesSpread_rightHandedTrefoilPDCode] at h
    exact h
  have hadd := kauffmanSpread_virtualizeCrossing_add_six hPl hAd 0
  refine ⟨isVAdequate_of_eq_virtualizeCrossing hAd 0,
    isPseudoAdequate_virtualizeCrossing_of_isPlanar_of_isAdequate hPl hAd 0,
    not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate hPl hAd 0,
    by omega, hsp'⟩

end ClassicalCorollary

end Papers.arxiv_2101_05999
