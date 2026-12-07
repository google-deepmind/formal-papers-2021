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
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry
import TauCeti.KnotTheory.PDCode.Reidemeister.Circle
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Kauffman
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Circles

/-!
# Generalized Reidemeister Equivalence, Divisibility by Four, and State Terms

Formalization of Section 2.1 (`2-1_Bracket.tex`) and the state-term degree estimates of Section 4.1
(`4-1_spanAdequate.tex`, equations `\eqref{MurasugiSpan_ThOdegDsAj}`,
`\eqref{MurasugiSpan_ThOdegDsBj}`, Lemma `\ref{odegsA(j)<sAudegsB(j)<sB}`, and inequalities
`\eqref{Atom_3_ThAproperOdegDsAj}`–`\eqref{Atom_3_ThAproperOdegDsBj}`) from Okamura–Sakai
(`arXiv:2101.05999v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.05999».IsVirtualMove`, `Papers.«arxiv-2101.05999».VirtualEquiv`: generalized
  (virtual) Reidemeister moves and equivalence on unoriented `TauCeti.PDCode`, omitting the planar
  face restriction on `insertClasp` while preserving `kauffmanSpread` and `componentCount`.
* `Papers.«arxiv-2101.05999».OrientedIsVirtualMove`,
  `Papers.«arxiv-2101.05999».OrientedVirtualEquiv`: oriented generalized Reidemeister moves and
  equivalence preserving `jonesPolynomial`, `jonesSpread`, and `componentCount`.
* `Papers.«arxiv-2101.05999».IsClassicalLink`,
  `Papers.«arxiv-2101.05999».OrientedIsClassicalLink`: representability by a planar diagram under
  generalized Reidemeister moves.
* `Papers.«arxiv-2101.05999».four_dvd_kauffmanSpread_of_isPlanar`,
  `Papers.«arxiv-2101.05999».IsClassicalLink.four_dvd_kauffmanSpread`: Lemma
  `\ref{ClassicalLemMultipleOf4}` (`4 ∣ D.kauffmanSpread` for every classical link diagram).
* `Papers.«arxiv-2101.05999».stateTerm`: individual state summand $\langle D/s \rangle$ in
  $\mathbb{Z}[T, T^{-1}]$, with exact extremal degree formulas, Lemma
  `\ref{odegsA(j)<sAudegsB(j)<sB}`, and sharpened strict bounds for non-increasing flips.
-/

public section

open scoped Finset LaurentPolynomial

namespace Papers.arxiv_2101_05999

open Equiv Finset LaurentPolynomial PaperLib.LaurentPolynomial TauCeti TemperleyLieb

universe u

private theorem eqvGen_map_rel {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ x y, r x y → s (f x) (f y)) {x y : α} (h : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) :=
  Relation.EqvGen.rec (motive := fun x y _ ↦ Relation.EqvGen s (f x) (f y))
    (fun _ _ hm ↦ .rel _ _ (hf _ _ hm)) (fun _ ↦ .refl _)
    (fun _ _ _ ih ↦ .symm _ _ ih) (fun _ _ _ _ _ ih₁ ih₂ ↦ .trans _ _ _ ih₁ ih₂) h

/-! ### Generalized (virtual) Reidemeister moves and invariance -/

section VirtualEquivalence

/-- Elementary generalized (virtual) Reidemeister moves between unoriented PD-codes
(`2-1_Bracket.tex`, `\cite{Kauffman99}` Figure 2). Since detour moves preserve the underlying
PD-code up to `relabel`/`rotateCrossing` and allow arbitrary arcs to be brought adjacent,
`insertClasp` carries no planar face restriction. -/
inductive IsVirtualMove : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop
  /-- Relabelling half-edges and crossings (planar isotopy / virtual detour isomorphism). -/
  | relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
      IsVirtualMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩
  /-- Rotating the starting slot of crossing `i` and toggling its over-strand bit. -/
  | rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
      IsVirtualMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩
  /-- First Reidemeister move inserting a kink at half-edge `h`. -/
  | reidemeisterOne {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
      IsVirtualMove ⟨n, D⟩ ⟨n + 1, D.reidemeisterOne h b⟩
  /-- First Reidemeister move inserting a kink on an isolated crossingless circle. -/
  | adjoinKink {n : ℕ} (D : PDCode n) (b : Bool) :
      IsVirtualMove ⟨n, D.adjoinCircle⟩ ⟨n + 1, D.adjoinKink b⟩
  /-- Generalized second Reidemeister move inserting a clasp on any two distinct arcs. -/
  | insertClasp {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p) :
      IsVirtualMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩
  /-- Second Reidemeister move pushing an isolated circle across an arc. -/
  | insertCircleClasp {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
      IsVirtualMove ⟨n, D.adjoinCircle⟩ ⟨n + 2, D.insertCircleClasp p b⟩
  /-- Second Reidemeister move linking two isolated circles. -/
  | adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
      IsVirtualMove ⟨n, D.adjoinCircle.adjoinCircle⟩ ⟨n + 2, D.adjoinTwoCircleClasp b⟩
  /-- Third Reidemeister move across a triangle of three crossings. -/
  | reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
      (h : D.HasReidemeisterThreeTriangle c) :
      IsVirtualMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩

/-- Generalized Reidemeister equivalence of unoriented PD-codes. -/
def VirtualEquiv {n m : ℕ} (D : PDCode n) (D' : PDCode m) : Prop :=
  Relation.EqvGen IsVirtualMove ⟨n, D⟩ ⟨m, D'⟩

/-- Definitional characterization of `VirtualEquiv`. -/
theorem virtualEquiv_def {n m : ℕ} (D : PDCode n) (D' : PDCode m) :
    VirtualEquiv D D' ↔ Relation.EqvGen IsVirtualMove ⟨n, D⟩ ⟨m, D'⟩ :=
  Iff.rfl

/-- Reflexivity of `VirtualEquiv`. -/
@[refl]
theorem VirtualEquiv.refl {n : ℕ} (D : PDCode n) : VirtualEquiv D D :=
  Relation.EqvGen.refl _

/-- Symmetry of `VirtualEquiv`. -/
@[symm]
theorem VirtualEquiv.symm {n m : ℕ} {D : PDCode n} {D' : PDCode m} (h : VirtualEquiv D D') :
    VirtualEquiv D' D :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `VirtualEquiv`. -/
@[trans]
theorem VirtualEquiv.trans {n m k : ℕ} {D : PDCode n} {D' : PDCode m} {D'' : PDCode k}
    (h₁ : VirtualEquiv D D') (h₂ : VirtualEquiv D' D'') : VirtualEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Elimination principle for `VirtualEquiv`. -/
theorem VirtualEquiv.induction {motive : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop}
    (move : ∀ {x y}, IsVirtualMove x y → motive x y) (refl : ∀ x, motive x x)
    (symm : ∀ {x y : Σ n, PDCode n}, VirtualEquiv x.2 y.2 → motive x y → motive y x)
    (trans : ∀ {x y z : Σ n, PDCode n}, VirtualEquiv x.2 y.2 → VirtualEquiv y.2 z.2 →
      motive x y → motive y z → motive x z)
    {n m : ℕ} {D : PDCode n} {D' : PDCode m} (h : VirtualEquiv D D') :
    motive ⟨n, D⟩ ⟨m, D'⟩ :=
  Relation.EqvGen.rec (motive := fun x y _ ↦ motive x y)
    (fun _ _ ↦ move) refl (fun _ _ ↦ symm) (fun _ _ _ ↦ trans) h

/-- Every elementary classical Reidemeister move is a generalized Reidemeister move. -/
theorem isVirtualMove_of_isReidemeisterMove {x y : Σ n, PDCode n}
    (h : PDCode.IsReidemeisterMove x y) : IsVirtualMove x y := by
  cases h with
  | relabel D half cross => exact .relabel D half cross
  | rotateCrossing D i => exact .rotateCrossing D i
  | reidemeisterOne D h b => exact .reidemeisterOne D h b
  | adjoinKink D b => exact .adjoinKink D b
  | insertClasp D p q b hqp hqe _ => exact .insertClasp D p q b hqp hqe
  | insertCircleClasp D p b => exact .insertCircleClasp D p b
  | adjoinTwoCircleClasp D b => exact .adjoinTwoCircleClasp D b
  | reidemeisterThree D c htri => exact .reidemeisterThree D c htri

/-- Classical Reidemeister equivalence implies generalized Reidemeister equivalence. -/
theorem virtualEquiv_of_reidemeisterEquiv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : PDCode.ReidemeisterEquiv D D') : VirtualEquiv D D' :=
  eqvGen_map_rel id (fun _ _ ↦ isVirtualMove_of_isReidemeisterMove)
    ((PDCode.reidemeisterEquiv_def D D').mp h)

/-- Every elementary generalized Reidemeister move preserves the number of link components. -/
theorem IsVirtualMove.componentCount_eq {x y : Σ n, PDCode n} (h : IsVirtualMove x y) :
    x.2.componentCount = y.2.componentCount := by
  cases h with
  | relabel D half cross => simp
  | rotateCrossing D i => simp
  | reidemeisterOne D p b => simp [PDCode.componentCount_eq]
  | adjoinKink D b => simp
  | insertClasp D p q b hqp hqe => simp [PDCode.componentCount_eq]
  | insertCircleClasp D p b => simp
  | adjoinTwoCircleClasp D b => simp
  | reidemeisterThree D c _ => simp

/-- Generalized Reidemeister equivalence preserves the number of link components. -/
theorem VirtualEquiv.componentCount_eq {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : VirtualEquiv D D') : D.componentCount = D'.componentCount :=
  congrArg (Quot.lift (fun x : Σ n, PDCode n ↦ x.2.componentCount)
    (fun _ _ ↦ IsVirtualMove.componentCount_eq)) (Quot.eqvGen_sound h)

private theorem neg_bif_pow_three_zpow {R : Type*} [CommRing R] (b : Bool) (a : Rˣ) :
    (-(((bif b then a else a⁻¹ : Rˣ) : R) ^ 3)) =
      (((-a ^ 3) ^ (if b then 1 else -1 : ℤ) : Rˣ) : R) := by
  cases b <;> simp

/-- Every elementary generalized Reidemeister move scales the unnormalized Kauffman bracket by
`(-a ^ 3) ^ k` for some universal exponent `k : ℤ`. -/
theorem IsVirtualMove.exists_kauffmanBracket_eq {x y : Σ n, PDCode n} (h : IsVirtualMove x y) :
    ∃ k : ℤ, ∀ {R : Type u} [CommRing R] (a : Rˣ),
      y.2.kauffmanBracket a = (((-a ^ 3) ^ k : Rˣ) : R) * x.2.kauffmanBracket a := by
  cases h with
  | relabel D half cross => exact ⟨0, fun a ↦ by simp⟩
  | rotateCrossing D i => exact ⟨0, fun a ↦ by simp⟩
  | reidemeisterOne D p b =>
      exact ⟨if b then 1 else -1, fun a ↦ by
        rw [PDCode.kauffmanBracket_reidemeisterOne, neg_bif_pow_three_zpow]⟩
  | adjoinKink D b =>
      exact ⟨if b then 1 else -1, fun a ↦ by
        rw [PDCode.kauffmanBracket_adjoinKink, neg_bif_pow_three_zpow]⟩
  | insertClasp D p q b hqp hqe =>
      exact ⟨0, fun a ↦ by rw [PDCode.kauffmanBracket_insertClasp, zpow_zero, Units.val_one,
        one_mul]⟩
  | insertCircleClasp D p b =>
      exact ⟨0, fun a ↦ by rw [PDCode.kauffmanBracket_insertCircleClasp, zpow_zero, Units.val_one,
        one_mul]⟩
  | adjoinTwoCircleClasp D b =>
      exact ⟨0, fun a ↦ by rw [PDCode.kauffmanBracket_adjoinTwoCircleClasp, zpow_zero,
        Units.val_one, one_mul]⟩
  | reidemeisterThree D c htri =>
      exact ⟨0, fun a ↦ by rw [PDCode.kauffmanBracket_reidemeisterThree D c htri a, zpow_zero,
        Units.val_one, one_mul]⟩

/-- Under generalized Reidemeister equivalence, the unnormalized Kauffman bracket scales by a
single universal framing power `(-a ^ 3) ^ k`. -/
theorem VirtualEquiv.exists_kauffmanBracket_eq {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : VirtualEquiv D D') :
    ∃ k : ℤ, ∀ {R : Type u} [CommRing R] (a : Rˣ),
      D'.kauffmanBracket a = (((-a ^ 3) ^ k : Rˣ) : R) * D.kauffmanBracket a := by
  refine h.induction
    (motive := fun x y ↦ ∃ k : ℤ, ∀ {R : Type u} [CommRing R] (a : Rˣ),
      y.2.kauffmanBracket a = (((-a ^ 3) ^ k : Rˣ) : R) * x.2.kauffmanBracket a)
    (fun hm ↦ hm.exists_kauffmanBracket_eq) (fun _ ↦ ⟨0, fun _ ↦ by simp⟩)
    (fun _ ih ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · obtain ⟨k, hk⟩ := ih
    exact ⟨-k, fun a ↦ by
      rw [hk a, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_mul]⟩
  · obtain ⟨k₁, hk₁⟩ := ih₁
    obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨k₂ + k₁, fun a ↦ by rw [hk₂ a, hk₁ a, ← mul_assoc, ← Units.val_mul, ← zpow_add]⟩

private theorem neg_unit_T_cube_zpow (k : ℤ) :
    (((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((-1 : ℤ) ^ k.natAbs) * T (3 * k) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  have hbase : ((-((isUnit_T (R := ℤ) 1).unit ^ 3) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = C (-1) * T 3 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, hu, T_pow, map_neg, map_one, neg_one_mul]
    rfl
  have hbase_inv : (((-((isUnit_T (R := ℤ) 1).unit ^ 3))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C (-1) * T (-3) := by
    rw [inv_neg, Units.val_neg, Units.inv_pow_eq_pow_inv, hu_inv, T_pow, map_neg, map_one,
      neg_one_mul]
    rfl
  induction k using Int.induction_on with
  | zero =>
      rw [zpow_zero, Units.val_one, Int.natAbs_zero, pow_zero, map_one, one_mul, mul_zero, T_zero]
  | succ m ih =>
      rw [zpow_add_one, Units.val_mul, ih, hbase, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
        Int.natAbs_natCast, pow_succ, map_mul,
        show (C ((-1 : ℤ) ^ m) * T (3 * (m : ℤ))) * (C (-1) * T 3) =
          (C ((-1 : ℤ) ^ m) * C (-1)) * (T (3 * (m : ℤ)) * T 3) by ring, ← T_add]
      exact congrArg (_ * T ·) (by ring)
  | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hbase_inv, ← sub_eq_add_neg,
        show (-(m : ℤ) - 1).natAbs = m + 1 by omega, show (-(m : ℤ)).natAbs = m by omega,
        pow_succ, map_mul,
        show (C ((-1 : ℤ) ^ m) * T (3 * -(m : ℤ))) * (C (-1) * T (-3)) =
          (C ((-1 : ℤ) ^ m) * C (-1)) * (T (3 * -(m : ℤ)) * T (-3)) by ring, ← T_add]
      exact congrArg (_ * T ·) (by ring)

private theorem expSpan_neg_eq (p : ℤ[T;T⁻¹]) : expSpan (-p) = expSpan p := by
  have hmax (q : ℤ[T;T⁻¹]) : maxExp (-q) = maxExp q := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · exact (maxExp_eq_iff (neg_ne_zero.mpr hq) _).mpr
        ⟨by simpa using coeff_maxExp_ne_zero hq,
          fun m hm ↦ by simpa using coeff_eq_zero_of_maxExp_lt q hm⟩
  rw [expSpan_def, expSpan_def, hmax, minExp_def, minExp_def, map_neg, hmax]

private theorem expSpan_unit_T_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (e : ℤ) (p : ℤ[T;T⁻¹]) :
    expSpan ((C s * T e) * p) = expSpan p := by
  rcases hs with rfl | rfl
  · rw [map_one, one_mul, expSpan_T_mul]
  · rw [map_neg, map_one, neg_one_mul, neg_mul, expSpan_neg_eq, expSpan_T_mul]

/-- **Generalized Reidemeister invariance of `kauffmanSpread`** (`2-1_Bracket.tex`, line 80). -/
theorem VirtualEquiv.kauffmanSpread_eq {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : VirtualEquiv D D') : D.kauffmanSpread = D'.kauffmanSpread := by
  obtain ⟨k, hk⟩ := h.exists_kauffmanBracket_eq
  have hEq : D'.intKauffmanBracket =
      (C ((-1 : ℤ) ^ k.natAbs) * T (3 * k)) * D.intKauffmanBracket := by
    rw [PDCode.intKauffmanBracket_def, PDCode.intKauffmanBracket_def,
      hk (isUnit_T (R := ℤ) 1).unit, neg_unit_T_cube_zpow]
  rw [PDCode.kauffmanSpread_def, PDCode.kauffmanSpread_def, hEq,
    expSpan_unit_T_mul (neg_one_pow_eq_or ℤ k.natAbs)]

/-- Oriented generalized (virtual) Reidemeister moves on `TauCeti.OrientedPDCode`. -/
inductive OrientedIsVirtualMove : (Σ n, OrientedPDCode n) → (Σ n, OrientedPDCode n) → Prop
  /-- Relabelling half-edges and crossings. -/
  | relabel {n m : ℕ} (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
      (cross : Fin n ≃ Fin m) : OrientedIsVirtualMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩
  /-- Rotating the starting slot of crossing `i`. -/
  | rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
      OrientedIsVirtualMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩
  /-- First Reidemeister move adding an oriented kink at half-edge `h`. -/
  | reidemeisterOne {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
      OrientedIsVirtualMove ⟨n, D⟩ ⟨n + 1, D.reidemeisterOne h b⟩
  /-- First Reidemeister move adding an oriented kink on a crossingless circle. -/
  | adjoinKink {n : ℕ} (D : OrientedPDCode n) (o b : Bool) :
      OrientedIsVirtualMove ⟨n, D.adjoinCircle o⟩ ⟨n + 1, D.adjoinKink o b⟩
  /-- Generalized second Reidemeister move inserting an oriented clasp on any two distinct arcs. -/
  | insertClasp {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p) :
      OrientedIsVirtualMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩
  /-- Second Reidemeister move between an arc and an isolated circle. -/
  | insertCircleClasp {n : ℕ} (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool) :
      OrientedIsVirtualMove ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D.insertCircleClasp p o b⟩
  /-- Second Reidemeister move between two isolated circles. -/
  | adjoinTwoCircleClasp {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
      OrientedIsVirtualMove ⟨n, (D.adjoinCircle o₁).adjoinCircle o₂⟩
        ⟨n + 2, D.adjoinTwoCircleClasp o₁ o₂ b⟩
  /-- Third Reidemeister move across a triangle of three crossings. -/
  | reidemeisterThree {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
      (h : D.HasReidemeisterThreeTriangle c) :
      OrientedIsVirtualMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩

/-- Generalized Reidemeister equivalence of oriented PD-codes. -/
def OrientedVirtualEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen OrientedIsVirtualMove ⟨n, D⟩ ⟨m, D'⟩

/-- Reflexivity of `OrientedVirtualEquiv`. -/
@[refl]
theorem OrientedVirtualEquiv.refl {n : ℕ} (D : OrientedPDCode n) : OrientedVirtualEquiv D D :=
  Relation.EqvGen.refl _

/-- Symmetry of `OrientedVirtualEquiv`. -/
@[symm]
theorem OrientedVirtualEquiv.symm {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : OrientedVirtualEquiv D D') : OrientedVirtualEquiv D' D :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `OrientedVirtualEquiv`. -/
@[trans]
theorem OrientedVirtualEquiv.trans {n m k : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    {D'' : OrientedPDCode k} (h₁ : OrientedVirtualEquiv D D')
    (h₂ : OrientedVirtualEquiv D' D'') : OrientedVirtualEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Every classical oriented Reidemeister move is an oriented generalized Reidemeister move. -/
theorem orientedIsVirtualMove_of_isReidemeisterMove {x y : Σ n, OrientedPDCode n}
    (h : OrientedPDCode.IsReidemeisterMove x y) : OrientedIsVirtualMove x y := by
  cases h with
  | relabel D half cross => exact .relabel D half cross
  | rotateCrossing D i => exact .rotateCrossing D i
  | reidemeisterOne D h b => exact .reidemeisterOne D h b
  | adjoinKink D o b => exact .adjoinKink D o b
  | insertClasp D p q b hqp hqe _ => exact .insertClasp D p q b hqp hqe
  | insertCircleClasp D p o b => exact .insertCircleClasp D p o b
  | adjoinTwoCircleClasp D o₁ o₂ b => exact .adjoinTwoCircleClasp D o₁ o₂ b
  | reidemeisterThree D c htri => exact .reidemeisterThree D c htri

/-- Classical oriented Reidemeister equivalence implies generalized Reidemeister equivalence. -/
theorem orientedVirtualEquiv_of_reidemeisterEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedPDCode.ReidemeisterEquiv D D') :
    OrientedVirtualEquiv D D' :=
  eqvGen_map_rel id (fun _ _ ↦ orientedIsVirtualMove_of_isReidemeisterMove)
    ((OrientedPDCode.reidemeisterEquiv_def D D').mp h)

/-- Forgetting orientation sends an elementary oriented virtual move to an unoriented one. -/
theorem OrientedIsVirtualMove.toPDCode {x y : Σ n, OrientedPDCode n}
    (h : OrientedIsVirtualMove x y) : IsVirtualMove ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := by
  cases h with
  | relabel D half cross =>
      simpa only [OrientedPDCode.relabel_toPDCode] using .relabel D.toPDCode half cross
  | rotateCrossing D i =>
      simpa only [OrientedPDCode.toPDCode_rotateCrossing] using .rotateCrossing D.toPDCode i
  | reidemeisterOne D h b =>
      simpa only [OrientedPDCode.toPDCode_reidemeisterOne] using
        .reidemeisterOne D.toPDCode h b
  | adjoinKink D o b =>
      simpa only [OrientedPDCode.toPDCode_adjoinCircle, OrientedPDCode.toPDCode_adjoinKink] using
        .adjoinKink D.toPDCode b
  | insertClasp D p q b hqp hqe =>
      simpa only [OrientedPDCode.toPDCode_insertClasp] using
        .insertClasp D.toPDCode p q b hqp hqe
  | insertCircleClasp D p o b =>
      simpa only [OrientedPDCode.toPDCode_adjoinCircle,
        OrientedPDCode.toPDCode_insertCircleClasp] using .insertCircleClasp D.toPDCode p b
  | adjoinTwoCircleClasp D o₁ o₂ b =>
      simpa only [OrientedPDCode.toPDCode_adjoinCircle,
        OrientedPDCode.toPDCode_adjoinTwoCircleClasp] using .adjoinTwoCircleClasp D.toPDCode b
  | reidemeisterThree D c htri =>
      simpa only [OrientedPDCode.toPDCode_reidemeisterThree] using
        .reidemeisterThree D.toPDCode c htri

/-- Forgetting orientation sends oriented virtual equivalence to unoriented virtual equivalence. -/
theorem OrientedVirtualEquiv.toPDCode {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : OrientedVirtualEquiv D D') : VirtualEquiv D.toPDCode D'.toPDCode :=
  eqvGen_map_rel (Sigma.map id fun _ ↦ OrientedPDCode.toPDCode)
    (fun _ _ ↦ OrientedIsVirtualMove.toPDCode) h

/-- Every elementary oriented generalized Reidemeister move preserves `jonesPolynomial`. -/
theorem OrientedIsVirtualMove.jonesPolynomial_eq {x y : Σ n, OrientedPDCode n}
    (h : OrientedIsVirtualMove x y) : x.2.jonesPolynomial = y.2.jonesPolynomial := by
  cases h with
  | relabel D half cross => exact (OrientedPDCode.jonesPolynomial_relabel D half cross).symm
  | rotateCrossing D i => exact (OrientedPDCode.jonesPolynomial_rotateCrossing D i).symm
  | reidemeisterOne D h b => exact (OrientedPDCode.jonesPolynomial_reidemeisterOne D h b).symm
  | adjoinKink D o b => exact (OrientedPDCode.jonesPolynomial_adjoinKink D o b).symm
  | insertClasp D p q b hqp hqe =>
      exact (OrientedPDCode.jonesPolynomial_insertClasp D p q b hqp hqe).symm
  | insertCircleClasp D p o b =>
      exact (OrientedPDCode.jonesPolynomial_insertCircleClasp D p o b).symm
  | adjoinTwoCircleClasp D o₁ o₂ b =>
      exact (OrientedPDCode.jonesPolynomial_adjoinTwoCircleClasp D o₁ o₂ b).symm
  | reidemeisterThree D c h =>
      exact (OrientedPDCode.jonesPolynomial_reidemeisterThree D c h).symm

/-- Generalized Reidemeister equivalence preserves `jonesPolynomial`. -/
theorem OrientedVirtualEquiv.jonesPolynomial_eq {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedVirtualEquiv D D') :
    D.jonesPolynomial = D'.jonesPolynomial :=
  congrArg (Quot.lift (fun x : Σ n, OrientedPDCode n ↦ x.2.jonesPolynomial)
    (fun _ _ ↦ OrientedIsVirtualMove.jonesPolynomial_eq)) (Quot.eqvGen_sound h)

/-- Generalized Reidemeister equivalence preserves `jonesSpread`. -/
theorem OrientedVirtualEquiv.jonesSpread_eq {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedVirtualEquiv D D') : D.jonesSpread = D'.jonesSpread := by
  simp only [OrientedPDCode.jonesSpread_def, h.jonesPolynomial_eq]

/-- Generalized Reidemeister equivalence preserves the number of link components. -/
theorem OrientedVirtualEquiv.componentCount_eq {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedVirtualEquiv D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount :=
  h.toPDCode.componentCount_eq

/-- An unoriented PD-code `D` represents a **classical link** if it is equivalent under
generalized Reidemeister moves to a planar diagram `D₀`. -/
def IsClassicalLink {n : ℕ} (D : PDCode n) : Prop :=
  ∃ (m : ℕ) (D₀ : PDCode m), VirtualEquiv D D₀ ∧ D₀.IsPlanar

/-- Definitional equality for `IsClassicalLink`. -/
theorem isClassicalLink_def {n : ℕ} (D : PDCode n) :
    IsClassicalLink D = ∃ (m : ℕ) (D₀ : PDCode m), VirtualEquiv D D₀ ∧ D₀.IsPlanar :=
  (rfl)

/-- Every planar PD-code represents a classical link. -/
theorem isClassicalLink_of_isPlanar {n : ℕ} {D : PDCode n} (hD : D.IsPlanar) :
    IsClassicalLink D :=
  ⟨n, D, VirtualEquiv.refl D, hD⟩

/-- `IsClassicalLink` is invariant under generalized Reidemeister equivalence. -/
theorem VirtualEquiv.isClassicalLink_iff {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : VirtualEquiv D D') : IsClassicalLink D ↔ IsClassicalLink D' :=
  ⟨fun ⟨k, D₀, hD, hp⟩ ↦ ⟨k, D₀, h.symm.trans hD, hp⟩,
    fun ⟨k, D₀, hD', hp⟩ ↦ ⟨k, D₀, h.trans hD', hp⟩⟩

/-- An oriented PD-code `D` represents a **classical link** if it is equivalent under oriented
generalized Reidemeister moves to a planar oriented diagram `D₀`. -/
def OrientedIsClassicalLink {n : ℕ} (D : OrientedPDCode n) : Prop :=
  ∃ (m : ℕ) (D₀ : OrientedPDCode m), OrientedVirtualEquiv D D₀ ∧ D₀.toPDCode.IsPlanar

/-- Forgetting orientations maps an oriented classical link to an unoriented classical link. -/
theorem OrientedIsClassicalLink.isClassicalLink {n : ℕ} {D : OrientedPDCode n}
    (h : OrientedIsClassicalLink D) : IsClassicalLink D.toPDCode := by
  obtain ⟨m, D₀, hEq, hp⟩ := h
  exact ⟨m, D₀.toPDCode, hEq.toPDCode, hp⟩

end VirtualEquivalence

/-! ### Divisibility of the classical span by 4 (`\label{ClassicalLemMultipleOf4}`) -/

section DivisibleByFour

private theorem coeff_jonesDelta_pow_succ_eq (k : ℕ) (d : ℤ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (k + 1)).coeff d =
      -((jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d - 2) +
        (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d + 2)) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  have hδ : jonesDelta (isUnit_T (R := ℤ) 1).unit = -(T 2 + T (-2)) := by
    rw [jonesDelta_def, hu, hu_inv, T_pow, T_pow]
    rfl
  rw [pow_succ', hδ, neg_mul, add_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_T_mul, sub_neg_eq_add]

private theorem coeff_jonesDelta_pow_eq_zero_of_lt_or_gt {k : ℕ} {d : ℤ}
    (hd : 2 * (k : ℤ) < d ∨ d < -2 * (k : ℤ)) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff d = 0 := by
  induction k generalizing d with
  | zero =>
      rw [pow_zero, ← T_zero, T_apply, ite_eq_right_iff]
      omega
  | succ k ih =>
      rw [coeff_jonesDelta_pow_succ_eq, ih (by omega), ih (by omega)]
      simp

private theorem coeff_jonesDelta_pow_max_eq (k : ℕ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (2 * (k : ℤ)) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [← T_zero]
  | succ k ih =>
      rw [coeff_jonesDelta_pow_succ_eq,
        coeff_jonesDelta_pow_eq_zero_of_lt_or_gt (k := k) (d := 2 * ((k + 1 : ℕ) : ℤ) + 2)
          (.inl (by omega)),
        add_zero, show 2 * ((k + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega, ih, pow_succ',
        neg_one_mul]

private theorem coeff_jonesDelta_pow_min_eq (k : ℕ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (-2 * (k : ℤ)) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [← T_zero]
  | succ k ih =>
      rw [coeff_jonesDelta_pow_succ_eq,
        coeff_jonesDelta_pow_eq_zero_of_lt_or_gt (k := k) (d := -2 * ((k + 1 : ℕ) : ℤ) - 2)
          (.inr (by omega)),
        zero_add, show -2 * ((k + 1 : ℕ) : ℤ) + 2 = -2 * (k : ℤ) by omega, ih, pow_succ',
        neg_one_mul]

private theorem jonesDelta_pow_coeff_mod_four {k : ℕ} {d : ℤ}
    (hd : (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff d ≠ 0) :
    (d - 2 * (k : ℤ)) % 4 = 0 := by
  induction k generalizing d with
  | zero =>
      rw [pow_zero, ← T_zero, T_apply] at hd
      have hd0 : d = 0 := by
        by_contra h
        exact hd (ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm h)
      subst hd0
      simp
  | succ k ih =>
      rw [coeff_jonesDelta_pow_succ_eq] at hd
      have hne : (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d - 2) ≠ 0 ∨
          (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d + 2) ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2, add_zero, neg_zero] at hd
        exact hd rfl
      rcases hne with h1 | h2
      · have hm := ih h1
        omega
      · have hm := ih h2
        omega

private theorem stateWeight_unit_T {n : ℕ} (s : Fin n → Bool) :
    (PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) =
      T ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) := by
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  rw [PDCode.stateWeight_def, Units.coe_prod]
  have hterm (i : Fin n) :
      ((bif s i then (isUnit_T (R := ℤ) 1).unit else (isUnit_T (R := ℤ) 1).unit⁻¹ :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (if s i = false then -1 else 1) := by
    cases s i <;> simp [hu_inv]
  simp_rw [hterm, ← LaurentPolynomial.T_sum]
  congr 1
  rw [Finset.natCast_card_filter, Finset.mul_sum, show (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) by simp,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

/-- When `0 < D.componentCount`, all nonzero terms of the Kauffman bracket of a planar PD-code
have exponents congruent to `n + 2 * (s_A(D) - 1)` modulo `4`. -/
theorem intKauffmanBracket_coeff_mod_four_of_isPlanar {n : ℕ} {D : PDCode n} (hD : D.IsPlanar)
    (hcpos : 0 < D.componentCount) {d : ℤ} (hd : D.intKauffmanBracket.coeff d ≠ 0) :
    (d - ((n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1))) % 4 = 0 := by
  rw [PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_def, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply'] at hd
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [stateWeight_unit_T, LaurentPolynomial.coeff_T_mul] at hs
  have hm := jonesDelta_pow_coeff_mod_four hs
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hcpos s
  have hmod := hD.card_false_add_stateLoopCount_mod_two_eq s (fun _ ↦ true)
  have hf0 : (#{i : Fin n | (fun _ : Fin n ↦ true) i = false} : ℕ) = 0 := by simp
  rw [hf0, zero_add, ← PDCode.allALoopCount_def] at hmod
  omega

/-- **Multiple-of-4 Kauffman span (planar version)**: the Kauffman bracket span of any planar
link diagram is divisible by `4`. -/
theorem four_dvd_kauffmanSpread_of_isPlanar {n : ℕ} {D : PDCode n} (hD : D.IsPlanar) :
    4 ∣ D.kauffmanSpread := by
  by_cases hc : D.componentCount = 0
  · rw [PDCode.kauffmanSpread_eq_zero_of_componentCount_eq_zero hc]
    exact dvd_zero 4
  · have hcpos : 0 < D.componentCount := Nat.pos_of_ne_zero hc
    rcases eq_or_ne D.intKauffmanBracket 0 with h0 | hne
    · simp [PDCode.kauffmanSpread_def, h0]
    · have hmax := intKauffmanBracket_coeff_mod_four_of_isPlanar hD hcpos
        (coeff_maxExp_ne_zero hne)
      have hmin_ne : D.intKauffmanBracket.coeff D.kauffmanMinExp ≠ 0 := by
        rw [PDCode.kauffmanMinExp_def]
        exact ((minExp_eq_iff hne (minExp D.intKauffmanBracket)).mp rfl).1
      have hmin := intKauffmanBracket_coeff_mod_four_of_isPlanar hD hcpos hmin_ne
      rw [← PDCode.kauffmanMaxExp_def] at hmax
      have hsub : ((D.kauffmanMaxExp - D.kauffmanMinExp) : ℤ) % 4 = 0 := by omega
      rw [← PDCode.natCast_kauffmanSpread] at hsub
      exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hsub)

/-- **Multiple-of-4 Kauffman span**: if a virtual link diagram `D` represents a classical link, then
its Kauffman bracket spread is divisible by `4`. -/
theorem IsClassicalLink.four_dvd_kauffmanSpread {n : ℕ} {D : PDCode n} (hD : IsClassicalLink D) :
    4 ∣ D.kauffmanSpread := by
  obtain ⟨m, D₀, hEq, hp⟩ := hD
  rw [hEq.kauffmanSpread_eq]
  exact four_dvd_kauffmanSpread_of_isPlanar hp

/-- For any oriented classical link diagram, `2 ∣ D.jonesSpread`
(`4 ∣ 2 * D.jonesSpread = D.toPDCode.kauffmanSpread`). -/
theorem OrientedIsClassicalLink.two_dvd_jonesSpread {n : ℕ} {D : OrientedPDCode n}
    (hD : OrientedIsClassicalLink D) : 2 ∣ D.jonesSpread := by
  have hdvd := hD.isClassicalLink.four_dvd_kauffmanSpread
  rw [OrientedPDCode.kauffmanSpread_toPDCode] at hdvd
  omega

end DivisibleByFour

/-! ### Individual state terms and extremal degree estimates (`\label{odegsA(j)<sAudegsB(j)<sB}`) -/

section StateTerms

variable {n : ℕ}

/-- The individual Kauffman bracket state summand $\langle D/s \rangle \in \mathbb{Z}[T, T^{-1}]$
associated with a state `s : Fin n → Bool` (`2-1_Bracket.tex`, `4-1_spanAdequate.tex`). -/
noncomputable def stateTerm (D : PDCode n) (s : Fin n → Bool) : ℤ[T;T⁻¹] :=
  (PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) *
    (jonesDelta (isUnit_T (R := ℤ) 1).unit) ^ (D.stateLoopCount s - 1)

/-- Definitional equality for `stateTerm`. -/
theorem stateTerm_def (D : PDCode n) (s : Fin n → Bool) :
    stateTerm D s =
      (PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) *
        (jonesDelta (isUnit_T (R := ℤ) 1).unit) ^ (D.stateLoopCount s - 1) :=
  (rfl)

/-- The universal integer Kauffman bracket is the sum of `stateTerm D s` over all states `s`. -/
theorem intKauffmanBracket_eq_sum_stateTerm (D : PDCode n) :
    D.intKauffmanBracket = ∑ s : Fin n → Bool, stateTerm D s := by
  rw [PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_def]
  rfl

private theorem coeff_stateTerm_eq (D : PDCode n) (s : Fin n → Bool) (d : ℤ) :
    (stateTerm D s).coeff d =
      (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (D.stateLoopCount s - 1)).coeff
        (d - ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ))) := by
  rw [stateTerm_def, stateWeight_unit_T, LaurentPolynomial.coeff_T_mul]

/-- If `0 < D.componentCount`, the leading coefficient of `stateTerm D s` at
`(n - 2 #B(s)) + 2 (ℓ(s) - 1)` is `(-1) ^ (ℓ(s) - 1) ≠ 0`. -/
theorem coeff_stateTerm_max {D : PDCode n} (hc : 0 < D.componentCount) (s : Fin n → Bool) :
    (stateTerm D s).coeff
        (((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) + 2 * ((D.stateLoopCount s : ℤ) - 1)) =
      (-1 : ℤ) ^ (D.stateLoopCount s - 1) := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  rw [coeff_stateTerm_eq]
  have hdiff :
      (((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) +
          2 * ((D.stateLoopCount s : ℤ) - 1)) -
        ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) =
      2 * ((D.stateLoopCount s - 1 : ℕ) : ℤ) := by
    omega
  rw [hdiff, coeff_jonesDelta_pow_max_eq]

/-- If `0 < D.componentCount`, the lowest coefficient of `stateTerm D s` at
`(n - 2 #B(s)) - 2 (ℓ(s) - 1)` is `(-1) ^ (ℓ(s) - 1) ≠ 0`. -/
theorem coeff_stateTerm_min {D : PDCode n} (hc : 0 < D.componentCount) (s : Fin n → Bool) :
    (stateTerm D s).coeff
        (((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) - 2 * ((D.stateLoopCount s : ℤ) - 1)) =
      (-1 : ℤ) ^ (D.stateLoopCount s - 1) := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  rw [coeff_stateTerm_eq]
  have hdiff :
      (((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) -
          2 * ((D.stateLoopCount s : ℤ) - 1)) -
        ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) =
      -2 * ((D.stateLoopCount s - 1 : ℕ) : ℤ) := by
    omega
  rw [hdiff, coeff_jonesDelta_pow_min_eq]

/-- For a diagram with `0 < D.componentCount`, every state term `stateTerm D s` is nonzero. -/
theorem stateTerm_ne_zero {D : PDCode n} (hc : 0 < D.componentCount) (s : Fin n → Bool) :
    stateTerm D s ≠ 0 := by
  intro h0
  have h := coeff_stateTerm_max hc s
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  exact pow_ne_zero _ (by decide) h.symm

/-- **Exact maximum degree of a state term**:
$\odeg\langle D/s \rangle = n - 2\beta(s) + 2(\sharp D(s) - 1)$. -/
theorem maxExp_stateTerm {D : PDCode n} (hc : 0 < D.componentCount) (s : Fin n → Bool) :
    maxExp (stateTerm D s) =
      ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) + 2 * ((D.stateLoopCount s : ℤ) - 1) := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  refine (maxExp_eq_iff (stateTerm_ne_zero hc s) _).mpr ⟨?_, fun m hm ↦ ?_⟩
  · rw [coeff_stateTerm_max hc s]
    exact pow_ne_zero _ (by decide)
  · rw [coeff_stateTerm_eq]
    exact coeff_jonesDelta_pow_eq_zero_of_lt_or_gt (.inl (by omega))

/-- **Exact minimum degree of a state term**:
$\udeg\langle D/s \rangle = n - 2\beta(s) - 2(\sharp D(s) - 1)$. -/
theorem minExp_stateTerm {D : PDCode n} (hc : 0 < D.componentCount) (s : Fin n → Bool) :
    minExp (stateTerm D s) =
      ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) - 2 * ((D.stateLoopCount s : ℤ) - 1) := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  refine (minExp_eq_iff (stateTerm_ne_zero hc s) _).mpr ⟨?_, fun m hm ↦ ?_⟩
  · rw [coeff_stateTerm_min hc s]
    exact pow_ne_zero _ (by decide)
  · rw [coeff_stateTerm_eq]
    exact coeff_jonesDelta_pow_eq_zero_of_lt_or_gt (.inr (by omega))

/-- Maximum degree of the state term `s_A(S)` obtained by flipping `S` from all-`A`:
$\odeg\langle D/s_A(S) \rangle = c(D) - 2|S| + 2\sharp D(s_A(S)) - 2$. -/
theorem maxExp_stateTerm_allAFlipState {D : PDCode n} (hc : 0 < D.componentCount)
    (S : Finset (Fin n)) :
    maxExp (stateTerm D (allAFlipState S)) =
      (n : ℤ) - 2 * (#S : ℤ) + 2 * (D.stateLoopCount (allAFlipState S) : ℤ) - 2 := by
  rw [maxExp_stateTerm hc, card_filter_allAFlipState_eq_false]
  ring

/-- Minimum degree of the state term `s_B(S)` obtained by flipping `S` from all-`B`:
$\udeg\langle D/s_B(S) \rangle = -c(D) + 2|S| - 2\sharp D(s_B(S)) + 2$. -/
theorem minExp_stateTerm_allBFlipState {D : PDCode n} (hc : 0 < D.componentCount)
    (S : Finset (Fin n)) :
    minExp (stateTerm D (allBFlipState S)) =
      -(n : ℤ) + 2 * (#S : ℤ) - 2 * (D.stateLoopCount (allBFlipState S) : ℤ) + 2 := by
  have hle : #S ≤ n := by simpa using card_le_univ S
  rw [minExp_stateTerm hc, card_filter_allBFlipState_eq_false, Nat.cast_sub hle]
  ring

/-- Maximum degree of the all-`A` state term:
$\odeg\langle D/s_A \rangle = c(D) + 2\sharp D(s_A) - 2$. -/
theorem maxExp_stateTerm_true {D : PDCode n} (hc : 0 < D.componentCount) :
    maxExp (stateTerm D (fun _ ↦ true)) = (n : ℤ) + 2 * (D.allALoopCount : ℤ) - 2 := by
  have h := maxExp_stateTerm_allAFlipState hc (∅ : Finset (Fin n))
  simpa [PDCode.allALoopCount_def] using h

/-- Minimum degree of the all-`B` state term:
$\udeg\langle D/s_B \rangle = -c(D) - 2\sharp D(s_B) + 2$. -/
theorem minExp_stateTerm_false {D : PDCode n} (hc : 0 < D.componentCount) :
    minExp (stateTerm D (fun _ ↦ false)) = -(n : ℤ) - 2 * (D.allBLoopCount : ℤ) + 2 := by
  have h := minExp_stateTerm_allBFlipState hc (∅ : Finset (Fin n))
  simpa [PDCode.allBLoopCount_def] using h

/-- For every state `s_A(S)` obtained by flipping crossings from `s_A`,
$\odeg\langle D/s_A(S) \rangle \le \odeg\langle D/s_A \rangle$. -/
theorem maxExp_stateTerm_allAFlipState_le {D : PDCode n} (hc : 0 < D.componentCount)
    (S : Finset (Fin n)) :
    maxExp (stateTerm D (allAFlipState S)) ≤ maxExp (stateTerm D (fun _ ↦ true)) := by
  rw [maxExp_stateTerm_allAFlipState hc S, maxExp_stateTerm_true hc]
  have hle := stateLoopCount_allAFlipState_le D S
  omega

/-- For every state `s_B(S)` obtained by flipping crossings from `s_B`,
$\udeg\langle D/s_B(S) \rangle \ge \udeg\langle D/s_B \rangle$. -/
theorem minExp_stateTerm_false_le_allBFlipState {D : PDCode n} (hc : 0 < D.componentCount)
    (S : Finset (Fin n)) :
    minExp (stateTerm D (fun _ ↦ false)) ≤ minExp (stateTerm D (allBFlipState S)) := by
  rw [minExp_stateTerm_false hc, minExp_stateTerm_allBFlipState hc S]
  have hle := stateLoopCount_allBFlipState_le D S
  omega

/-- Upper bracket degree bound by the all-`A` state term:
$\odeg\langle D \rangle \le \odeg\langle D/s_A \rangle$. -/
theorem kauffmanMaxExp_le_maxExp_stateTerm_true {D : PDCode n} (hc : 0 < D.componentCount) :
    D.kauffmanMaxExp ≤ maxExp (stateTerm D (fun _ ↦ true)) := by
  rw [maxExp_stateTerm_true hc]
  have hA : 1 ≤ D.allALoopCount := by
    rw [PDCode.allALoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  rcases eq_or_ne D.intKauffmanBracket 0 with h0 | hne
  · simp only [PDCode.kauffmanMaxExp_def, h0, maxExp_zero]
    omega
  · by_contra hgt
    exact coeff_maxExp_ne_zero hne
      (PDCode.coeff_intKauffmanBracket_eq_zero_of_gt hc
        (by rw [← PDCode.kauffmanMaxExp_def]; omega))

/-- Lower bracket degree bound by the all-`B` state term:
$\udeg\langle D/s_B \rangle \le \udeg\langle D \rangle$. -/
theorem minExp_stateTerm_false_le_kauffmanMinExp {D : PDCode n} (hc : 0 < D.componentCount) :
    minExp (stateTerm D (fun _ ↦ false)) ≤ D.kauffmanMinExp := by
  rw [minExp_stateTerm_false hc]
  have hB : 1 ≤ D.allBLoopCount := by
    rw [PDCode.allBLoopCount_def]
    exact D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  rcases eq_or_ne D.intKauffmanBracket 0 with h0 | hne
  · simp only [PDCode.kauffmanMinExp_def, h0, minExp_zero]
    omega
  · by_contra hlt
    have hmin_ne : D.intKauffmanBracket.coeff D.kauffmanMinExp ≠ 0 := by
      rw [PDCode.kauffmanMinExp_def]
      exact ((minExp_eq_iff hne (minExp D.intKauffmanBracket)).mp rfl).1
    exact hmin_ne (PDCode.coeff_intKauffmanBracket_eq_zero_of_lt hc (by omega))

/-- Universal state-term upper bound on the Kauffman span:
$\Span\langle D \rangle \le \odeg\langle D/s_A \rangle - \udeg\langle D/s_B \rangle$. -/
theorem kauffmanSpread_le_sub_stateTerm {D : PDCode n} (hc : 0 < D.componentCount) :
    (D.kauffmanSpread : ℤ) ≤
      maxExp (stateTerm D (fun _ ↦ true)) - minExp (stateTerm D (fun _ ↦ false)) := by
  rw [PDCode.natCast_kauffmanSpread]
  have hmax := kauffmanMaxExp_le_maxExp_stateTerm_true hc
  have hmin := minExp_stateTerm_false_le_kauffmanMinExp hc
  omega

/-- Sharpened upper state-term inequality when some flipped crossing in a nonempty set `S` does not
increase the all-`A` circle count. -/
theorem maxExp_stateTerm_allAFlipState_le_sub_two {D : PDCode n} (hc : 0 < D.componentCount)
    {S : Finset (Fin n)} {c : Fin n} (hcS : c ∈ S)
    (hle : D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) :
    maxExp (stateTerm D (allAFlipState S)) ≤ maxExp (stateTerm D (fun _ ↦ true)) - 2 := by
  rw [maxExp_stateTerm_allAFlipState hc S, maxExp_stateTerm_true hc]
  have h := stateLoopCount_allAFlipState_le_add_sub_one hcS hle
  have hcard : 1 ≤ #S := Finset.card_pos.mpr ⟨c, hcS⟩
  omega

/-- Strict upper state-term inequality
($\odeg\langle D/s_A(S) \rangle < \odeg\langle D/s_A \rangle$) when every single-crossing flip
from `s_A` does not increase the circle count and `S.Nonempty`. -/
theorem maxExp_stateTerm_allAFlipState_lt {D : PDCode n} (hc : 0 < D.componentCount)
    {S : Finset (Fin n)} (hS : S.Nonempty)
    (hA : ∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ true) c) ≤ D.allALoopCount) :
    maxExp (stateTerm D (allAFlipState S)) < maxExp (stateTerm D (fun _ ↦ true)) := by
  obtain ⟨c, hcS⟩ := hS
  have h := maxExp_stateTerm_allAFlipState_le_sub_two hc hcS (hA c)
  omega

/-- Sharpened lower state-term inequality when some flipped crossing in a nonempty set `S` does not
increase the all-`B` circle count. -/
theorem minExp_stateTerm_allBFlipState_ge_add_two {D : PDCode n} (hc : 0 < D.componentCount)
    {S : Finset (Fin n)} {c : Fin n} (hcS : c ∈ S)
    (hle : D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount) :
    minExp (stateTerm D (fun _ ↦ false)) + 2 ≤ minExp (stateTerm D (allBFlipState S)) := by
  rw [minExp_stateTerm_false hc, minExp_stateTerm_allBFlipState hc S]
  have h := stateLoopCount_allBFlipState_le_add_sub_one hcS hle
  have hcard : 1 ≤ #S := Finset.card_pos.mpr ⟨c, hcS⟩
  omega

/-- Strict lower state-term inequality
(`\udeg\langle D/s_B \rangle < \udeg\langle D/s_B(S) \rangle`) when every single-crossing flip
from `s_B` does not increase the circle count and `S.Nonempty`. -/
theorem minExp_stateTerm_false_lt_allBFlipState {D : PDCode n} (hc : 0 < D.componentCount)
    {S : Finset (Fin n)} (hS : S.Nonempty)
    (hB : ∀ c : Fin n, D.stateLoopCount (flipCrossingState (fun _ ↦ false) c) ≤ D.allBLoopCount) :
    minExp (stateTerm D (fun _ ↦ false)) < minExp (stateTerm D (allBFlipState S)) := by
  obtain ⟨c, hcS⟩ := hS
  have h := minExp_stateTerm_allBFlipState_ge_add_two hc hcS (hB c)
  omega

end StateTerms

end Papers.arxiv_2101_05999
