module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Kleinfeld, Yoav Segev, "Alternative
   rings whose associators are not zero-divisors", arXiv:2106.11100v2,
   https://arxiv.org/abs/2106.11100, DOI: https://doi.org/10.1007/s00013-021-01646-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Octonion.BruckKleinfeld
public import Papers.arxiv_2106_11100.Preliminaries

import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Alternative Rings Whose Associators Are Not Zero Divisors: Main Theorem

This module formalizes Section 1 (`Main Theorem`, ``) and the full conclusion of
Section 3 (including the one-sided zero-divisor refinements of Remark 3.2, ``) of
Erwin Kleinfeld and Yoav Segev, *Alternative rings whose associators are not zero-divisors*,
`arXiv:2106.11100v2` (*Arch. Math.* 2021, DOI `10.1007/s00013-021-01646-5`), completely under
standard Lean axioms.

Given a nonassociative (not necessarily unital) alternative ring `R` whose nonzero associators
`(x, y, z) = (x * y) * z - x * (y * z)` are not zero divisors:
- **Part (a)** (`main_theorem_part_a`): `R` has no zero divisors (`NoZeroDivisors R`).
- **Part (b)** (`main_theorem_part_b`): if moreover `¬ ∀ x : R, (2 : ℕ) • x = 0`, then the
  central fraction ring `F = NonAssocRing.CentralFractionRing R` is a field (the fraction field
  of `NonAssocRing.assocCenter R`), and the central quotient `E = NonAssocRing.CentralQuotient R`
  is an `8`-dimensional alternative division algebra over `F` with center
  `NonAssocRing.assocCenter E ≃+* F`, isomorphic over `F` to a Cayley--Dickson octonion algebra
  `NonAssocRing.CayleyDicksonOctonion F α β γ` for nonzero `α, β, γ : F`.
- **Remark 3.2 refinements** (`main_theorem_leftZeroDivisor`, `main_theorem_rightZeroDivisor`):
  both parts remain valid when the hypothesis on nonzero associators is weakened to assuming only
  that no nonzero associator is a left zero divisor (or only that no nonzero associator is a right
  zero divisor).

## Main declarations

- `Papers.arxiv_2106_11100.main_theorem_part_a`: Main Theorem, Part (a).
- `Papers.arxiv_2106_11100.main_theorem_part_b`: Main Theorem, Part (b).
- `Papers.arxiv_2106_11100.main_theorem`: Main Theorem, Parts (a) and (b) combined.
- `Papers.arxiv_2106_11100.main_theorem_leftZeroDivisor`,
  `Papers.arxiv_2106_11100.main_theorem_rightZeroDivisor`: one-sided zero-divisor refinements
  from Remark 3.2.
- `Papers.arxiv_2106_11100.main_theorem_fractionField_and_embedding`: canonical embedding
  of `R` into `CentralQuotient R` and fraction-field presentation of `CentralFractionRing R` over
  `assocCenter R`.
- `Papers.arxiv_2106_11100.main_theorem_part_b_unital`: identification of the center of
  `CentralQuotient R` with Mathlib's `FractionRing (assocCenter R)` when `R` is unital.
- `Papers.arxiv_2106_11100.cayleyDickson_quaternion_int_main_theorem_witness`: joint
  non-vacuity witness on `TauCeti.CayleyDickson ℍ[ℤ]`.

## Source correspondence

- `main.tex` (`arXiv:2106.11100v2`):
  - Main Theorem (``), Part (a) — `main_theorem_part_a`, `main_theorem`
  - Main Theorem (``), Part (b) — `main_theorem_part_b`, `main_theorem`,
    `main_theorem_part_b_unital`
  - Section 3, Proof of the Main Theorem via `[BK]` (Bruck--Kleinfeld 1951, Theorem A) —
    `NonAssocRing.bruck_kleinfeld_centralQuotient`, `main_theorem_part_b`
  - Remark 3.2 (``) — `main_theorem_leftZeroDivisor`,
    `main_theorem_rightZeroDivisor`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_11100

open NonAssocRing

section Helpers

private lemma exists_ringCommutator_ne_zero_of_not_associative
    {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] [NoZeroDivisors R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R)) :
    ∃ a b : R, a * b - b * a ≠ 0 := by
  by_contra hcomm
  push Not at hcomm
  let instComm : NonUnitalNonAssocCommRing R :=
    { ‹NonUnitalNonAssocRing R› with mul_comm := fun a b ↦ sub_eq_zero.mp (hcomm a b) }
  apply h_nonassoc
  refine ⟨fun x y z ↦ sub_eq_zero.mp ?_⟩
  have hsq : associator x y z * associator x y z = 0 :=
    @NonAssocRing.associator_sq_eq_zero_of_comm R instComm ‹IsAlternative R› x y z
  exact mul_self_eq_zero.mp hsq

private lemma nontrivial_assocCenter_of_nucleus_eq_assocCenter
    {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] [NoZeroDivisors R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_eq : nucleus R = assocCenter R) :
    Nontrivial (assocCenter R) := by
  obtain ⟨a, b, hab⟩ := exists_ringCommutator_ne_zero_of_not_associative h_nonassoc
  let v : R := a * b - b * a
  have hv4_ne : (v * v) * (v * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hab hab) (mul_ne_zero hab hab)
  have hv4_mem : (v * v) * (v * v) ∈ assocCenter R := by
    rw [← h_eq]
    exact sq_mul_sq_commutator_mem_nucleus a b
  exact ⟨⟨⟨(v * v) * (v * v), hv4_mem⟩, 0, fun h0 ↦ hv4_ne (congrArg Subtype.val h0)⟩⟩

private lemma nucleus_eq_assocCenter_of_not_isRightZeroDivisor
    {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_right : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsRightZeroDivisor (associator x y z)) :
    nucleus R = assocCenter R := by
  have h_op_nonassoc : ¬ Std.Associative (· * · : Rᵐᵒᵖ → Rᵐᵒᵖ → Rᵐᵒᵖ) := fun ⟨h⟩ ↦
    h_nonassoc ⟨fun x y z ↦ MulOpposite.op_injective
      (h (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x)).symm⟩
  have h_op_left : ∀ x y z : Rᵐᵒᵖ,
      associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z) := by
    intro x y z hne
    rw [associator_op_eq_op_associator] at hne ⊢
    rw [MulOpposite.op_ne_zero_iff] at hne
    rw [isLeftZeroDivisor_op_iff]
    exact h_assoc_right (MulOpposite.unop x) (MulOpposite.unop y) (MulOpposite.unop z) hne
  have h_op_eq : nucleus Rᵐᵒᵖ = assocCenter Rᵐᵒᵖ :=
    nucleus_eq_assocCenter_of_not_isLeftZeroDivisor h_op_nonassoc h_op_left
  refine le_antisymm (fun n hn ↦ mem_assocCenter_iff.mpr ⟨hn, fun x ↦ ?_⟩) assocCenter_le_nucleus
  have h_op_nuc : MulOpposite.op n ∈ nucleus Rᵐᵒᵖ := by
    rw [← leftNucleus_eq_nucleus Rᵐᵒᵖ, mem_leftNucleus_iff]
    intro y z
    rw [associator_op_eq_op_associator, MulOpposite.unop_op,
      mem_leftNucleus_iff.mp (nucleus_le_leftNucleus hn), MulOpposite.op_zero]
  have h_op_cen : MulOpposite.op n ∈ assocCenter Rᵐᵒᵖ := h_op_eq ▸ h_op_nuc
  have hcomm := (mem_assocCenter_iff.mp h_op_cen).2 (MulOpposite.op x)
  exact (MulOpposite.op_injective (by simpa only [← MulOpposite.op_mul] using hcomm)).symm

private lemma main_theorem_part_b_core {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_nzd : NoZeroDivisors R) (h_eq : nucleus R = assocCenter R)
    (h_char : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    IsField (CentralFractionRing R) ∧
      Module.Finite (CentralFractionRing R) (CentralQuotient R) ∧
      Module.finrank (CentralFractionRing R) (CentralQuotient R) = 8 ∧
      IsDivisionRing (CentralQuotient R) ∧
      Nonempty (assocCenter (CentralQuotient R) ≃+* CentralFractionRing R) ∧
      ∃ α β γ : CentralFractionRing R, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty
          (CentralQuotient R ≃ₙₐ[CentralFractionRing R] CayleyDicksonOctonion
            (CentralFractionRing R) α β γ) := by
  have : NoZeroDivisors R := h_nzd
  have : Nontrivial (assocCenter R) :=
    nontrivial_assocCenter_of_nucleus_eq_assocCenter h_nonassoc h_eq
  obtain ⟨hfin, hrank, hdiv, α, β, γ, hα, hβ, hγ, he⟩ :=
    bruck_kleinfeld_centralQuotient h_nonassoc h_char
  exact ⟨isField_centralFractionRing, hfin, hrank, hdiv,
    ⟨(assocCenterCentralQuotientEquiv R).symm⟩, α, β, γ, hα, hβ, hγ, he⟩

end Helpers

section MainTheorem

/-- **Main Theorem, Part (a)** (``): if `R` is a proper (nonassociative) non-unital
alternative ring in which no nonzero associator is a zero divisor, then `R` has no zero
divisors. -/
theorem main_theorem_part_a {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    NoZeroDivisors R :=
  noZeroDivisors_of_associator_not_isZeroDivisor h_nonassoc h_assoc

/-- **Main Theorem, Part (b)** (``): if `R` is a proper (nonassociative) non-unital
alternative ring in which no nonzero associator is a zero divisor and
`¬ ∀ x : R, (2 : ℕ) • x = 0`, then `F = CentralFractionRing R` is a field (the fraction field of
the center `assocCenter R`), and the central quotient `E = CentralQuotient R` is an `8`-dimensional
alternative division algebra over `F` with center `assocCenter E ≃+* F` and an `F`-linear
isomorphism `CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ` for nonzero `α, β, γ : F`. -/
theorem main_theorem_part_b {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z))
    (h_char : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R
    IsField F ∧
      IsDivisionRing (CentralQuotient R) ∧
      Module.Finite F (CentralQuotient R) ∧
      Module.finrank F (CentralQuotient R) = 8 ∧
      Nonempty (assocCenter (CentralQuotient R) ≃+* F) ∧
      ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  obtain ⟨hF, hfin, hrank, hdiv, hc, α, β, γ, hα, hβ, hγ, he⟩ :=
    main_theorem_part_b_core h_nonassoc (main_theorem_part_a h_nonassoc h_assoc)
      (nucleus_eq_assocCenter_of_associator h_nonassoc h_assoc) h_char
  exact ⟨hF, hdiv, hfin, hrank, hc, α, β, γ, hα, hβ, hγ, he⟩

/-- **Main Theorem** (``, Parts (a) and (b)): any proper (nonassociative) non-unital
alternative ring `R` whose nonzero associators are not zero divisors has no zero divisors, and
when `¬ ∀ x : R, (2 : ℕ) • x = 0`, its central quotient `CentralQuotient R` over
`F = CentralFractionRing R` is an `8`-dimensional Cayley--Dickson octonion division algebra over
its center `assocCenter (CentralQuotient R) ≃+* F`. -/
theorem main_theorem {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    NoZeroDivisors R ∧
      (¬ (∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧
          IsDivisionRing (CentralQuotient R) ∧
          Module.Finite F (CentralQuotient R) ∧
          Module.finrank F (CentralQuotient R) = 8 ∧
          Nonempty (assocCenter (CentralQuotient R) ≃+* F) ∧
          ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) :=
  ⟨main_theorem_part_a h_nonassoc h_assoc, main_theorem_part_b h_nonassoc h_assoc⟩

/-- **Remark 3.2 (left zero-divisor refinement)** (``): both parts of the Main
Theorem hold assuming only that no nonzero associator of `R` is a left zero divisor. -/
theorem main_theorem_leftZeroDivisor {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z)) :
    NoZeroDivisors R ∧
      (¬ (∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧
          IsDivisionRing (CentralQuotient R) ∧
          Module.Finite F (CentralQuotient R) ∧
          Module.finrank F (CentralQuotient R) = 8 ∧
          Nonempty (assocCenter (CentralQuotient R) ≃+* F) ∧
          ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) := by
  have hnzd : NoZeroDivisors R :=
    noZeroDivisors_of_associator_not_isLeftZeroDivisor h_nonassoc h_assoc
  refine ⟨hnzd, fun h_char ↦ ?_⟩
  obtain ⟨hF, hfin, hrank, hdiv, hc, α, β, γ, hα, hβ, hγ, he⟩ :=
    main_theorem_part_b_core h_nonassoc hnzd
      (nucleus_eq_assocCenter_of_not_isLeftZeroDivisor h_nonassoc h_assoc) h_char
  exact ⟨hF, hdiv, hfin, hrank, hc, α, β, γ, hα, hβ, hγ, he⟩

/-- **Remark 3.2 (right zero-divisor refinement)** (``): both parts of the Main
Theorem hold assuming only that no nonzero associator of `R` is a right zero divisor. -/
theorem main_theorem_rightZeroDivisor {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsRightZeroDivisor (associator x y z)) :
    NoZeroDivisors R ∧
      (¬ (∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧
          IsDivisionRing (CentralQuotient R) ∧
          Module.Finite F (CentralQuotient R) ∧
          Module.finrank F (CentralQuotient R) = 8 ∧
          Nonempty (assocCenter (CentralQuotient R) ≃+* F) ∧
          ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) := by
  have hnzd : NoZeroDivisors R :=
    noZeroDivisors_of_associator_not_isRightZeroDivisor h_nonassoc h_assoc
  refine ⟨hnzd, fun h_char ↦ ?_⟩
  obtain ⟨hF, hfin, hrank, hdiv, hc, α, β, γ, hα, hβ, hγ, he⟩ :=
    main_theorem_part_b_core h_nonassoc hnzd
      (nucleus_eq_assocCenter_of_not_isRightZeroDivisor h_nonassoc h_assoc) h_char
  exact ⟨hF, hdiv, hfin, hrank, hc, α, β, γ, hα, hβ, hγ, he⟩

/-- **Unital center-fraction-field identification**: when `R` is unital (`[NonAssocRing R]`),
`CentralFractionRing R` is canonically isomorphic to Mathlib's `FractionRing (assocCenter R)`, and
the center of `CentralQuotient R` is canonically isomorphic to `FractionRing (assocCenter R)`. -/
theorem main_theorem_part_b_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    Nonempty (CentralFractionRing R ≃+* FractionRing (assocCenter R)) ∧
      Nonempty (assocCenter (CentralQuotient R) ≃+* FractionRing (assocCenter R)) := by
  have : NoZeroDivisors R := main_theorem_part_a h_nonassoc h_assoc
  have : Nontrivial R := ⟨⟨1, 0, fun h10 ↦ h_nonassoc ⟨fun a b c ↦ by
    have : ∀ x : R, x = 0 := fun x ↦ by rw [← one_mul x, h10, zero_mul]
    rw [this ((a * b) * c), this (a * (b * c))]⟩⟩⟩
  exact ⟨⟨centralFractionRingEquivFractionRing R⟩,
    ⟨(assocCenterCentralQuotientEquiv R).symm.trans (centralFractionRingEquivFractionRing R)⟩⟩

/-- **Canonical embedding and fraction-field property**: under the hypotheses of the Main
Theorem, `toCentralQuotient R : R →ₙ+* CentralQuotient R` and
`toCentralFractionRing R : assocCenter R →ₙ+* CentralFractionRing R` are injective, and every
element of `CentralFractionRing R` is a fraction `a * c⁻¹` of elements of `assocCenter R`. -/
theorem main_theorem_fractionField_and_embedding {R : Type*} [NonUnitalNonAssocRing R]
    [IsAlternative R]
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    IsField (CentralFractionRing R) ∧
      Function.Injective (toCentralQuotient R) ∧
      Function.Injective (toCentralFractionRing R) ∧
      ∀ x : CentralFractionRing R, ∃ a c : assocCenter R, c ≠ 0 ∧
        x * toCentralFractionRing R c = toCentralFractionRing R a := by
  have : NoZeroDivisors R := main_theorem_part_a h_nonassoc h_assoc
  have : Nontrivial (assocCenter R) :=
    nontrivial_assocCenter_of_nucleus_eq_assocCenter h_nonassoc
      (nucleus_eq_assocCenter_of_associator h_nonassoc h_assoc)
  refine ⟨isField_centralFractionRing, toCentralQuotient_injective,
    toCentralFractionRing_injective, fun x ↦ ?_⟩
  obtain ⟨a, c, hc, rfl⟩ := CentralFractionRing.exists_mk_of_nonempty x
  refine ⟨a, c, ne_zero_of_mem_centralRegular hc, ?_⟩
  rw [toCentralFractionRing_eq_mk_mul c hc, toCentralFractionRing_eq_mk_mul a hc,
    CentralFractionRing.mk_mul, CentralFractionRing.mk_eq_mk_iff]
  ac_rfl

end MainTheorem

section JointNonVacuityWitness

open scoped Quaternion in
/-- Joint non-vacuity witness on the integral Cayley--Dickson octonions
`R = TauCeti.CayleyDickson ℍ[ℤ]`: `R` is a non-division alternative ring satisfying all hypotheses
of `main_theorem` and `(2 : ℕ) • R ≠ {0}`, so `main_theorem` certifies both
`NoZeroDivisors (TauCeti.CayleyDickson ℍ[ℤ])` and that
`CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])` is an `8`-dimensional Cayley--Dickson octonion
division algebra over its center `CentralFractionRing (TauCeti.CayleyDickson ℍ[ℤ])`. -/
theorem cayleyDickson_quaternion_int_main_theorem_witness :
    let R := TauCeti.CayleyDickson ℍ[ℤ]
    let F := CentralFractionRing R
    NoZeroDivisors R ∧
      (IsField F ∧ IsDivisionRing (CentralQuotient R) ∧
        Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
        Nonempty (assocCenter (CentralQuotient R) ≃+* F) ∧
        ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
          Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) := by
  obtain ⟨_, h_nonassoc, h_assoc⟩ := cayleyDickson_quaternion_int_associator_not_isZeroDivisor
  have h_char : ¬ ∀ x : TauCeti.CayleyDickson ℍ[ℤ], (2 : ℕ) • x = 0 := fun h ↦ by
    have h1 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.re) (h 1)
    change (1 + 1 : ℤ) = 0 at h1
    omega
  obtain ⟨h_nzd, h_b⟩ := main_theorem h_nonassoc h_assoc
  exact ⟨h_nzd, h_b h_char⟩

end JointNonVacuityWitness

end Papers.arxiv_2106_11100

end
