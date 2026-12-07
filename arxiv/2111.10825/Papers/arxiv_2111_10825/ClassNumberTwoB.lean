module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2111_10825.CaseEngines

import PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber

/-!
# Class Number 2 Cases (d ∈ {91, 115, 123, 187, 235, 267, 403, 427})

Complete classification of the representable positive-definite integral unary Hermitian lattices
`𝔖_d(1)` and exact evaluation of the unary `g`-invariant `g_d(1) = 4` for the remaining eight
class-number-2 imaginary quadratic fields `ℚ(√(-d))` with
`d ∈ {91, 115, 123, 187, 235, 267, 403, 427}`, following Section 3 of Jingbo Liu, *g-invariant on
unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
(`arXiv:2111.10825v3`), proved under standard Lean axioms.

## Main declarations

- Excluded-parameter lists: `Papers.arxiv_2111_10825.excl_91`, `excl_115`, `excl_123`,
  `excl_187`, `excl_235`, `excl_267`, `excl_403`, `excl_427`.
- Non-principal ideal class representatives and specifications:
  `Papers.arxiv_2111_10825.idealTwo_91`, `idealTwo_91_def`, `idealTwo_91_spec`, ...,
  `idealTwo_427`, `idealTwo_427_def`, `idealTwo_427_spec`.
- Full case classifications and unary `g`-invariant evaluations:
  `Papers.arxiv_2111_10825.case_91_summary`, `gInvariantUnary_91`, ...,
  `Papers.arxiv_2111_10825.case_427_summary`, `gInvariantUnary_427`.

## Source correspondence

- `main.tex` (Section 3, Cases 11–18, and
  Theorem 3.1 entries for `d ∈ {91, 115, 123, 187, 235, 267, 403, 427}`).

## Formalization notes

None.
-/

public section

open Module Submodule
open PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### Shared Ideal, Threshold, and Shifted-Engine Helpers -/

section Helpers

private lemma not_isSquare_natCast_of_between {k m : ℕ} (hlo : m * m < k)
    (hhi : k < (m + 1) * (m + 1)) : ¬ IsSquare (k : ℤ) := by
  rintro ⟨a, ha⟩
  have hnat : a.natAbs * a.natAbs = k := by
    have hZ : ((a.natAbs * a.natAbs : ℕ) : ℤ) = (k : ℤ) := by
      rw [Nat.cast_mul, ← sq, Int.natAbs_sq, sq]
      exact ha.symm
    exact_mod_cast hZ
  by_cases hle : a.natAbs ≤ m
  · exact absurd hnat (ne_of_lt ((Nat.mul_le_mul hle hle).trans_lt hlo))
  · have hge : m + 1 ≤ a.natAbs := by omega
    exact absurd hnat (ne_of_gt (hhi.trans_le (Nat.mul_le_mul hge hge)))

private lemma idealTwo_spec_of_data {d k m : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberTwoRadicands) (hk : 0 < k) (s q u v w : ℤ)
    (hnorm : quadNormInt d s 1 = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    (hlo : m * m < k) (hhi : k < (m + 1) * (m + 1))
    (hlt : (k : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    let hsf := squarefree_of_mem_classNumberTwoRadicands hd_mem
    let I := Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf s 1}
    I ≠ ⊥ ∧ I * conjIdeal I = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))} ∧
      ¬ I.IsPrincipal := by
  intro hsf I
  obtain ⟨hne, hprod⟩ := mul_conjIdeal_span_pair_eq hsf hk s 1 q u v w hnorm hbez
  exact ⟨hne, hprod,
    not_isPrincipal_of_mul_conjIdeal_eq hsf hk hprod
      (not_isSquare_natCast_of_between hlo hhi) hlt⟩

private lemma classNumberTwo_summary_ge28 {d k minR : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberTwoRadicands) (hd4 : d % 4 = 3) (hd28 : 28 ≤ d)
    (hk : 0 < k) {s q u v w : ℤ}
    (hnorm : quadNormInt d s 1 = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    {I₂ : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)),
      mkInt (squarefree_of_mem_classNumberTwoRadicands hd_mem) s 1})
    (hI_ne : I₂ ≠ ⊥)
    (hprod : I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))})
    (hnp : ¬ I₂.IsPrincipal) {excl : List ℕ}
    (hrep : ∀ r : ℕ, 0 < r → minR ≤ r → r ∉ excl →
      ∃ a b : Fin 4 → ℤ,
        (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
          (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ))
    (hcheck : checkExcludedByClosure d k minR s 1 excl = true) :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂))) ∧
    gInvariantUnary d = 4 :=
  classNumberTwo_case_summary
    (squarefree_of_mem_classNumberTwoRadicands hd_mem)
    (classNumber_eq_two_of_mem_classNumberTwoRadicands hd_mem)
    hk hI_eq hI_ne hprod hnp
    (minUniversalNormCount_mod_four_eq_three_four hd4 hd28)
    hrep
    (fun _ hr hnot ↦
      not_isInUnaryRepSet_of_checkExcludedByClosure
        (squarefree_of_mem_classNumberTwoRadicands hd_mem) hk hnorm hbez hI_eq hI_ne hprod
        hcheck hr hnot)

private lemma classNumberTwo_summary_tables {d k minR : ℕ} [NeZero d]
    (hd_mem : d ∈ classNumberTwoRadicands) (hd4 : d % 4 = 3) (hd28 : 28 ≤ d)
    (hk : 0 < k) {s q u v w : ℤ}
    (hnorm : quadNormInt d s 1 = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + 1 else 2 * s) = 1)
    {I₂ : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d)),
      mkInt (squarefree_of_mem_classNumberTwoRadicands hd_mem) s 1})
    (hI_ne : I₂ ≠ ⊥)
    (hprod : I₂ * conjIdeal I₂ = Ideal.span {((k : ℕ) : 𝓞 (ImagQuadField d))})
    (hnp : ¬ I₂.IsPrincipal) {excl : List ℕ} {skipSeven : Bool}
    {shifts : List (ℕ × ℤ × ℤ)} {threeSqTbl smallTbl : List (ℕ × List (ℤ × ℤ))}
    (htbl3 : checkThreeSqExcTable d k s 1 skipSeven threeSqTbl = true)
    (hshifts : checkResidueShifts d k s 1 shifts = true)
    (hsmall : checkWitnessTable d k 4 s 1 smallTbl = true)
    (hcov : checkSmallRangeCovered k minR excl skipSeven shifts smallTbl = true)
    (hcheck : checkExcludedByClosure d k minR s 1 excl = true) :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂))) ∧
    gInvariantUnary d = 4 :=
  classNumberTwo_summary_ge28 hd_mem hd4 hd28 hk hnorm hbez hI_eq hI_ne hprod hnp
    (fun _ hr hmin hexcl ↦
      rep_of_residue_shifts_and_tables hd4 hk le_rfl
        (minUniversalNormCount_mod_four_eq_three_four hd4 hd28).le
        htbl3 hshifts hsmall hcov hr hmin hexcl)
    hcheck

private def checkResidueThreshold (k minR thr : ℕ) (excl : List ℕ) : Bool :=
  (List.range thr).all fun x ↦
    decide (x < minR) || x % k != thr % k || excl.contains x

private lemma ge_of_checkResidueThreshold {k minR thr r : ℕ} {excl : List ℕ}
    (hchk : checkResidueThreshold k minR thr excl = true)
    (hmin : minR ≤ r) (hexcl : r ∉ excl) (hmod : r % k = thr % k) :
    thr ≤ r := by
  by_contra hlt
  simp only [checkResidueThreshold, List.all_eq_true] at hchk
  have hx := hchk r (List.mem_range.mpr (by omega))
  have h1 : decide (r < minR) = false := decide_eq_false (by omega)
  have h2 : (r % k != thr % k) = false := bne_eq_false_iff_eq.mpr hmod
  simp only [h1, h2, Bool.false_or] at hx
  exact hexcl (List.contains_iff_mem.mp hx)

private lemma dvd_sub_of_mod_eq {k r₀ r : ℕ} (hle : r₀ ≤ r) (hmod : r % k = r₀ % k) :
    k ∣ r - r₀ := by
  refine ⟨r / k - r₀ / k, ?_⟩
  have h1 := Nat.div_add_mod r k
  have h2 := Nat.div_add_mod r₀ k
  have hle_div : r₀ / k ≤ r / k := Nat.div_le_div_right hle
  rw [Nat.mul_sub]
  omega

private lemma rep4_of_dvd {d k r : ℕ} (hd4 : d % 4 = 3) (hd28 : 28 ≤ d)
    (hr : 0 < r) (hmod : r % k = 0) (s : ℤ) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) :=
  exists_valid_norm_sum_mono (minUniversalNormCount_mod_four_eq_three_four hd4 hd28).le
    (exists_valid_norm_sum_of_dvd hr (Nat.dvd_of_mod_eq_zero hmod) s 1)

private lemma rep4_of_four_sq {d k minR r₀ r : ℕ} {s a₀ b₀ : ℤ} {excl : List ℕ}
    (hd4 : d % 4 = 3)
    (hval : isValidCoordBool d k s 1 a₀ b₀ = true)
    (hlin : 2 * a₀ + b₀ = 0)
    (hnorm : quadNormInt d a₀ b₀ = (k : ℤ) * (r₀ : ℤ))
    (hchk : checkResidueThreshold k minR r₀ excl = true)
    (hmin : minR ≤ r) (hexcl : r ∉ excl) (hmod : r % k = r₀ % k) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) :=
  have hle := ge_of_checkResidueThreshold hchk hmin hexcl hmod
  rep_of_shifted_four_squares s 1 a₀ b₀ r₀ r
    ((isValidCoordBool_eq_true_iff d k s 1 a₀ b₀).mp hval)
    (Or.inl ⟨hd4, hlin⟩) hnorm hle (dvd_sub_of_mod_eq hle hmod)

private lemma rep4_of_twoT_sq_sq {d k minR r₀ r : ℕ} {s a₁ b₁ : ℤ} {excl : List ℕ}
    (hval : isValidCoordBool d k s 1 a₁ b₁ = true)
    (hlin : (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ))
    (hnorm : quadNormInt d a₁ b₁ = (k : ℤ) * (r₀ : ℤ))
    (hchk : checkResidueThreshold k minR r₀ excl = true)
    (hmin : minR ≤ r) (hexcl : r ∉ excl) (hmod : r % k = r₀ % k) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) :=
  have hle := ge_of_checkResidueThreshold hchk hmin hexcl hmod
  exists_valid_norm_sum_mono (by decide : 3 ≤ 4)
    (rep_of_shifted_twoT_sq_sq s 1 a₁ b₁ r₀ r
      ((isValidCoordBool_eq_true_iff d k s 1 a₁ b₁).mp hval)
      (Or.inl hlin) hnorm hle (dvd_sub_of_mod_eq hle hmod))

private lemma rep4_of_twoT_twoT_sq {d k minR r₁ r : ℕ} {s a₁ b₁ : ℤ} {excl : List ℕ}
    (hval : isValidCoordBool d k s 1 a₁ b₁ = true)
    (hlin : (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ))
    (hnorm : quadNormInt d a₁ b₁ = (k : ℤ) * (r₁ : ℤ))
    (hchk : checkResidueThreshold k minR (r₁ + r₁) excl = true)
    (hmin : minR ≤ r) (hexcl : r ∉ excl) (hmod : r % k = (r₁ + r₁) % k) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) :=
  have hle := ge_of_checkResidueThreshold hchk hmin hexcl hmod
  exists_valid_norm_sum_mono (by decide : 3 ≤ 4)
    (rep_of_shifted_twoT_twoT_sq s 1 a₁ b₁ a₁ b₁ r₁ r₁ r
      ((isValidCoordBool_eq_true_iff d k s 1 a₁ b₁).mp hval)
      ((isValidCoordBool_eq_true_iff d k s 1 a₁ b₁).mp hval)
      (Or.inl hlin) (Or.inl hlin) hnorm hnorm hle (dvd_sub_of_mod_eq hle hmod))

private lemma rep4_of_const_twoT_sq_sq {d k minR rc r₁ r : ℕ} {s c e a₁ b₁ : ℤ} {excl : List ℕ}
    (hvalc : isValidCoordBool d k s 1 c e = true)
    (hval1 : isValidCoordBool d k s 1 a₁ b₁ = true)
    (hlin : (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ))
    (hnormc : quadNormInt d c e = (k : ℤ) * (rc : ℤ))
    (hnorm1 : quadNormInt d a₁ b₁ = (k : ℤ) * (r₁ : ℤ))
    (hchk : checkResidueThreshold k minR (rc + r₁) excl = true)
    (hmin : minR ≤ r) (hexcl : r ∉ excl) (hmod : r % k = (rc + r₁) % k) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) :=
  have hle := ge_of_checkResidueThreshold hchk hmin hexcl hmod
  rep_of_const_add_shifted_twoT_sq_sq s 1 c e a₁ b₁ rc r₁ r
    ((isValidCoordBool_eq_true_iff d k s 1 c e).mp hvalc)
    ((isValidCoordBool_eq_true_iff d k s 1 a₁ b₁).mp hval1)
    (Or.inl hlin) hnormc hnorm1 hle (dvd_sub_of_mod_eq hle hmod)

private lemma rep4_of_const_twoT_twoT_sq {d k minR rc r₁ r : ℕ} {s c e a₁ b₁ : ℤ} {excl : List ℕ}
    (hvalc : isValidCoordBool d k s 1 c e = true)
    (hval1 : isValidCoordBool d k s 1 a₁ b₁ = true)
    (hlin : (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ))
    (hnormc : quadNormInt d c e = (k : ℤ) * (rc : ℤ))
    (hnorm1 : quadNormInt d a₁ b₁ = (k : ℤ) * (r₁ : ℤ))
    (hchk : checkResidueThreshold k minR (rc + (r₁ + r₁)) excl = true)
    (hmin : minR ≤ r) (hexcl : r ∉ excl) (hmod : r % k = (rc + (r₁ + r₁)) % k) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) :=
  have hle := ge_of_checkResidueThreshold hchk hmin hexcl hmod
  rep_of_const_add_shifted_twoT_twoT_sq s 1 c e a₁ b₁ a₁ b₁ rc r₁ r₁ r
    ((isValidCoordBool_eq_true_iff d k s 1 c e).mp hvalc)
    ((isValidCoordBool_eq_true_iff d k s 1 a₁ b₁).mp hval1)
    ((isValidCoordBool_eq_true_iff d k s 1 a₁ b₁).mp hval1)
    (Or.inl hlin) (Or.inl hlin) hnormc hnorm1 hnorm1 hle (dvd_sub_of_mod_eq hle hmod)

private lemma rep4_mod3_case {d r₁ r : ℕ} {excl : List ℕ} (hd4 : d % 4 = 3) (hd28 : 28 ≤ d)
    (hval : isValidCoordBool d 3 1 1 2 (-1) = true)
    (hlin : (if d % 4 = 3 then 2 * (2 : ℤ) + (-1) else 2 * 2) = (3 : ℤ))
    (hnorm : quadNormInt d 2 (-1) = (3 : ℤ) * (r₁ : ℤ))
    (hr1_mod : r₁ % 3 = 2)
    (hchk1 : checkResidueThreshold 3 3 (r₁ + r₁) excl = true)
    (hchk2 : checkResidueThreshold 3 3 r₁ excl = true)
    (hr : 0 < r) (hmin : 3 ≤ r) (hexcl : r ∉ excl) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d 3 1 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (3 : ℤ) * (r : ℤ) := by
  have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
  match hm : r % 3 with
  | 0 => exact rep4_of_dvd hd4 hd28 hr hm 1
  | 1 =>
    exact rep4_of_twoT_twoT_sq hval hlin hnorm hchk1 hmin hexcl (by omega)
  | 2 =>
    exact rep4_of_twoT_sq_sq hval hlin hnorm hchk2 hmin hexcl (by omega)
  | _ + 3 => omega

end Helpers

/-! ### Case `d = 91` (`ℚ(√(-91))`) -/

section Case91

/-- Excluded positive integers `r ≥ 5` for the non-principal ideal class over `ℚ(√(-91))`. -/
@[expose] def excl_91 : List ℕ :=
  [6, 8, 9, 11, 16]

/-- The non-principal ideal `𝔘₂ = (7, 3 + ω₉₁)` of `𝓞 (ℚ(√(-91)))`. -/
noncomputable def idealTwo_91 : Ideal (𝓞 (ImagQuadField 91)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 91)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 3 1}

/-- Generator characterization of `idealTwo_91`. -/
theorem idealTwo_91_def (hsf : Squarefree 91) :
    idealTwo_91 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 91)), mkInt hsf 3 1} := by
  rw [idealTwo_91]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (7)`, and non-principality of
`idealTwo_91`. -/
theorem idealTwo_91_spec :
    idealTwo_91 ≠ ⊥ ∧
      idealTwo_91 * conjIdeal idealTwo_91 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 91))} ∧
      ¬ idealTwo_91.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 7) (m := 2) (s := 3) (q := 5)
    (u := -2) (v := 3) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma rep_91 (r : ℕ) (hr : 0 < r) (hmin : 5 ≤ r) (hexcl : r ∉ excl_91) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord 91 7 3 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 91 (a ℓ) (b ℓ)) = (7 : ℤ) * (r : ℤ) := by
  have hlt : r % 7 < 7 := Nat.mod_lt r (by decide)
  match hm : r % 7 with
  | 0 => exact rep4_of_dvd (by decide) (by decide) hr hm 3
  | 1 =>
    exact rep4_of_const_twoT_twoT_sq (c := 3) (e := 1) (a₁ := 3) (b₁ := 1) (rc := 5) (r₁ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 2 =>
    exact rep4_of_const_twoT_twoT_sq (c := -1) (e := 2) (a₁ := 3) (b₁ := 1) (rc := 13) (r₁ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 3 =>
    exact rep4_of_twoT_twoT_sq (a₁ := 3) (b₁ := 1) (r₁ := 5)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 4 =>
    exact rep4_of_const_twoT_sq_sq (c := -1) (e := 2) (a₁ := 3) (b₁ := 1) (rc := 13) (r₁ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 5 =>
    exact rep4_of_twoT_sq_sq (a₁ := 3) (b₁ := 1) (r₀ := 5)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 6 =>
    exact rep4_of_four_sq (a₀ := -1) (b₀ := 2) (r₀ := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | _ + 7 => omega

/-- Complete classification of `𝔖₉₁(1)` and exact evaluation `g₉₁(1) = 4` over `ℚ(√(-91))`. -/
theorem case_91_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 91 (bundledModelUnaryLattice idealTwo_91_spec.1 (by decide) hr
        idealTwo_91_spec.2.1) ↔ 5 ≤ r ∧ r ∉ excl_91) ∧
    (∀ Λ : BundledUnaryLattice 91,
      IsInUnaryRepSet 91 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 91 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_91 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 91 ((r₂ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealTwo_91))) ∧
    gInvariantUnary 91 = 4 :=
  classNumberTwo_summary_ge28 (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 5) (u := -2) (v := 3) (w := 0) (by decide) (by decide) rfl
    idealTwo_91_spec.1 idealTwo_91_spec.2.1 idealTwo_91_spec.2.2 rep_91 (by decide +kernel)

/-- Exact unary `g`-invariant `g₉₁(1) = 4` for `ℚ(√(-91))`. -/
theorem gInvariantUnary_91 : gInvariantUnary 91 = 4 :=
  case_91_summary.2.2

end Case91

/-! ### Case `d = 115` (`ℚ(√(-115))`) -/

section Case115

/-- Excluded positive integers `r ≥ 5` for the non-principal ideal class over `ℚ(√(-115))`. -/
@[expose] def excl_115 : List ℕ :=
  [6, 8, 9, 11, 13, 16, 18]

/-- The non-principal ideal `𝔘₂ = (5, -3 + ω₁₁₅)` of `𝓞 (ℚ(√(-115)))`. -/
noncomputable def idealTwo_115 : Ideal (𝓞 (ImagQuadField 115)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 115)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) (-3) 1}

/-- Generator characterization of `idealTwo_115`. -/
theorem idealTwo_115_def (hsf : Squarefree 115) :
    idealTwo_115 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 115)), mkInt hsf (-3) 1} := by
  rw [idealTwo_115]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (5)`, and non-principality of
`idealTwo_115`. -/
theorem idealTwo_115_spec :
    idealTwo_115 ≠ ⊥ ∧
      idealTwo_115 * conjIdeal idealTwo_115 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 115))} ∧
      ¬ idealTwo_115.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 5) (m := 2) (s := -3) (q := 7)
    (u := 3) (v := -2) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma rep_115 (r : ℕ) (hr : 0 < r) (hmin : 5 ≤ r) (hexcl : r ∉ excl_115) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord 115 5 (-3) 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 115 (a ℓ) (b ℓ)) = (5 : ℤ) * (r : ℤ) := by
  have hlt : r % 5 < 5 := Nat.mod_lt r (by decide)
  match hm : r % 5 with
  | 0 => exact rep4_of_dvd (by decide) (by decide) hr hm (-3)
  | 1 =>
    exact rep4_of_const_twoT_twoT_sq (c := 2) (e := 1) (a₁ := 2) (b₁ := 1) (rc := 7) (r₁ := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 2 =>
    exact rep4_of_twoT_sq_sq (a₁ := 2) (b₁ := 1) (r₀ := 7)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 3 =>
    exact rep4_of_four_sq (a₀ := -1) (b₀ := 2) (r₀ := 23)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 4 =>
    exact rep4_of_twoT_twoT_sq (a₁ := 2) (b₁ := 1) (r₁ := 7)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | _ + 5 => omega

/-- Complete classification of `𝔖₁₁₅(1)` and exact evaluation `g₁₁₅(1) = 4` over `ℚ(√(-115))`. -/
theorem case_115_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 115 (bundledModelUnaryLattice idealTwo_115_spec.1 (by decide) hr
        idealTwo_115_spec.2.1) ↔ 5 ≤ r ∧ r ∉ excl_115) ∧
    (∀ Λ : BundledUnaryLattice 115,
      IsInUnaryRepSet 115 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 115 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_115 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 115 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_115))) ∧
    gInvariantUnary 115 = 4 :=
  classNumberTwo_summary_ge28 (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 7) (u := 3) (v := -2) (w := 0) (by decide) (by decide) rfl
    idealTwo_115_spec.1 idealTwo_115_spec.2.1 idealTwo_115_spec.2.2 rep_115 (by decide +kernel)

/-- Exact unary `g`-invariant `g₁₁₅(1) = 4` for `ℚ(√(-115))`. -/
theorem gInvariantUnary_115 : gInvariantUnary 115 = 4 :=
  case_115_summary.2.2

end Case115

/-! ### Case `d = 123` (`ℚ(√(-123))`) -/

section Case123

/-- Excluded positive integers `r ≥ 3` for the non-principal ideal class over `ℚ(√(-123))`. -/
@[expose] def excl_123 : List ℕ :=
  [4, 5, 7, 8, 10, 13, 16, 19]

/-- The non-principal ideal `𝔘₂ = (3, 1 + ω₁₂₃)` of `𝓞 (ℚ(√(-123)))`. -/
noncomputable def idealTwo_123 : Ideal (𝓞 (ImagQuadField 123)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 123)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_123`. -/
theorem idealTwo_123_def (hsf : Squarefree 123) :
    idealTwo_123 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 123)), mkInt hsf 1 1} := by
  rw [idealTwo_123]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (3)`, and non-principality of
`idealTwo_123`. -/
theorem idealTwo_123_spec :
    idealTwo_123 ≠ ⊥ ∧
      idealTwo_123 * conjIdeal idealTwo_123 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 123))} ∧
      ¬ idealTwo_123.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 3) (m := 1) (s := 1) (q := 11)
    (u := 4) (v := -1) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Complete classification of `𝔖₁₂₃(1)` and exact evaluation `g₁₂₃(1) = 4` over `ℚ(√(-123))`. -/
theorem case_123_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 123 (bundledModelUnaryLattice idealTwo_123_spec.1 (by decide) hr
        idealTwo_123_spec.2.1) ↔ 3 ≤ r ∧ r ∉ excl_123) ∧
    (∀ Λ : BundledUnaryLattice 123,
      IsInUnaryRepSet 123 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 123 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_123 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 123 ((r₂ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealTwo_123))) ∧
    gInvariantUnary 123 = 4 :=
  classNumberTwo_summary_ge28 (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 11) (u := 4) (v := -1) (w := 0) (by decide) (by decide) rfl
    idealTwo_123_spec.1 idealTwo_123_spec.2.1 idealTwo_123_spec.2.2
    (fun _ hr hmin hexcl ↦
      rep4_mod3_case (r₁ := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide +kernel) hr hmin hexcl)
    (by decide +kernel)

/-- Exact unary `g`-invariant `g₁₂₃(1) = 4` for `ℚ(√(-123))`. -/
theorem gInvariantUnary_123 : gInvariantUnary 123 = 4 :=
  case_123_summary.2.2

end Case123

/-! ### Case `d = 187` (`ℚ(√(-187))`) -/

section Case187

/-- Excluded positive integers `r ≥ 7` for the non-principal ideal class over `ℚ(√(-187))`. -/
@[expose] def excl_187 : List ℕ :=
  [8, 9, 10, 12, 13, 15, 16, 19, 20, 23, 26, 27, 30, 37]

/-- The non-principal ideal `𝔘₂ = (7, -2 + ω₁₈₇)` of `𝓞 (ℚ(√(-187)))`. -/
noncomputable def idealTwo_187 : Ideal (𝓞 (ImagQuadField 187)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 187)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) (-2) 1}

/-- Generator characterization of `idealTwo_187`. -/
theorem idealTwo_187_def (hsf : Squarefree 187) :
    idealTwo_187 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 187)), mkInt hsf (-2) 1} := by
  rw [idealTwo_187]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (7)`, and non-principality of
`idealTwo_187`. -/
theorem idealTwo_187_spec :
    idealTwo_187 ≠ ⊥ ∧
      idealTwo_187 * conjIdeal idealTwo_187 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 187))} ∧
      ¬ idealTwo_187.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 7) (m := 2) (s := -2) (q := 7)
    (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private def shifts_187 : List (ℕ × ℤ × ℤ) :=
  [(29, 5, -2), (44, 12, -2), (17, -8, -1), (11, 6, -1), (61, 4, -3), (41, -9, -2)]

private def threeSqTbl_187 : List (ℕ × List (ℤ × ℤ)) :=
  [(15, [(12, -2), (4, -3)]), (23, [(6, -1), (6, -1), (17, -4)]),
   (28, [(5, -2), (2, -5)]), (31, [(-9, -2), (24, -4)]),
   (39, [(5, -2), (8, -6)])]

private def smallTbl_187 : List (ℕ × List (ℤ × ℤ)) :=
  [(22, [(6, -1), (6, -1)]), (33, [(6, -1), (6, -1), (6, -1)]),
   (34, [(-8, -1), (-8, -1)]), (40, [(6, -1), (5, -2)]),
   (47, [(-1, -1), (6, -1), (5, -2)]), (54, [(-1, -1), (-1, -1), (6, -1), (5, -2)]),
   (60, [(-1, -1), (-1, -1), (-8, -1), (5, -2)]), (66, [(6, -1), (6, -1), (12, -2)]),
   (78, [(-8, -1), (4, -3)]), (90, [(6, -1), (-10, -3)]),
   (93, [(-1, -1), (-1, -1), (-10, -3)]), (110, [(6, -1), (18, -3)])]

/-- Complete classification of `𝔖₁₈₇(1)` and exact evaluation `g₁₈₇(1) = 4` over `ℚ(√(-187))`. -/
theorem case_187_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 187 (bundledModelUnaryLattice idealTwo_187_spec.1 (by decide) hr
        idealTwo_187_spec.2.1) ↔ 7 ≤ r ∧ r ∉ excl_187) ∧
    (∀ Λ : BundledUnaryLattice 187,
      IsInUnaryRepSet 187 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 187 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 7 ≤ r₂ ∧ r₂ ∉ excl_187 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 187 ((r₂ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealTwo_187))) ∧
    gInvariantUnary 187 = 4 :=
  classNumberTwo_summary_tables (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 7) (u := 0) (v := 1) (w := 2) (by decide) (by decide) rfl
    idealTwo_187_spec.1 idealTwo_187_spec.2.1 idealTwo_187_spec.2.2
    (skipSeven := true) (shifts := shifts_187) (threeSqTbl := threeSqTbl_187)
    (smallTbl := smallTbl_187)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Exact unary `g`-invariant `g₁₈₇(1) = 4` for `ℚ(√(-187))`. -/
theorem gInvariantUnary_187 : gInvariantUnary 187 = 4 :=
  case_187_summary.2.2

end Case187

/-! ### Case `d = 235` (`ℚ(√(-235))`) -/

section Case235

/-- Excluded positive integers `r ≥ 5` for the non-principal ideal class over `ℚ(√(-235))`. -/
@[expose] def excl_235 : List ℕ :=
  [6, 7, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 24, 27, 29, 32, 34, 37, 42]

/-- The non-principal ideal `𝔘₂ = (5, 2 + ω₂₃₅)` of `𝓞 (ℚ(√(-235)))`. -/
noncomputable def idealTwo_235 : Ideal (𝓞 (ImagQuadField 235)) :=
  Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 235)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 2 1}

/-- Generator characterization of `idealTwo_235`. -/
theorem idealTwo_235_def (hsf : Squarefree 235) :
    idealTwo_235 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 235)), mkInt hsf 2 1} := by
  rw [idealTwo_235]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (5)`, and non-principality of
`idealTwo_235`. -/
theorem idealTwo_235_spec :
    idealTwo_235 ≠ ⊥ ∧
      idealTwo_235 * conjIdeal idealTwo_235 = Ideal.span {((5 : ℕ) : 𝓞 (ImagQuadField 235))} ∧
      ¬ idealTwo_235.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 5) (m := 2) (s := 2) (q := 13)
    (u := -5) (v := 2) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma rep_235 (r : ℕ) (hr : 0 < r) (hmin : 5 ≤ r) (hexcl : r ∉ excl_235) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord 235 5 2 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 235 (a ℓ) (b ℓ)) = (5 : ℤ) * (r : ℤ) := by
  have hlt : r % 5 < 5 := Nat.mod_lt r (by decide)
  match hm : r % 5 with
  | 0 => exact rep4_of_dvd (by decide) (by decide) hr hm 2
  | 1 =>
    exact rep4_of_twoT_twoT_sq (a₁ := 2) (b₁ := 1) (r₁ := 13)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 2 =>
    exact rep4_of_four_sq (a₀ := -1) (b₀ := 2) (r₀ := 47)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 3 =>
    exact rep4_of_twoT_sq_sq (a₁ := 2) (b₁ := 1) (r₀ := 13)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 4 =>
    exact rep4_of_const_twoT_twoT_sq (c := 2) (e := 1) (a₁ := 2) (b₁ := 1) (rc := 13) (r₁ := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | _ + 5 => omega

/-- Complete classification of `𝔖₂₃₅(1)` and exact evaluation `g₂₃₅(1) = 4` over `ℚ(√(-235))`. -/
theorem case_235_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 235 (bundledModelUnaryLattice idealTwo_235_spec.1 (by decide) hr
        idealTwo_235_spec.2.1) ↔ 5 ≤ r ∧ r ∉ excl_235) ∧
    (∀ Λ : BundledUnaryLattice 235,
      IsInUnaryRepSet 235 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 235 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 5 ≤ r₂ ∧ r₂ ∉ excl_235 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 235 ((r₂ : ℚ) / (5 : ℚ))) (modelUnaryLattice idealTwo_235))) ∧
    gInvariantUnary 235 = 4 :=
  classNumberTwo_summary_ge28 (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 13) (u := -5) (v := 2) (w := 0) (by decide) (by decide) rfl
    idealTwo_235_spec.1 idealTwo_235_spec.2.1 idealTwo_235_spec.2.2 rep_235 (by decide +kernel)

/-- Exact unary `g`-invariant `g₂₃₅(1) = 4` for `ℚ(√(-235))`. -/
theorem gInvariantUnary_235 : gInvariantUnary 235 = 4 :=
  case_235_summary.2.2

end Case235

/-! ### Case `d = 267` (`ℚ(√(-267))`) -/

section Case267

/-- Excluded positive integers `r ≥ 3` for the non-principal ideal class over `ℚ(√(-267))`. -/
@[expose] def excl_267 : List ℕ :=
  [4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 25, 28, 31, 34, 37, 40, 43]

/-- The non-principal ideal `𝔘₂ = (3, 1 + ω₂₆₇)` of `𝓞 (ℚ(√(-267)))`. -/
noncomputable def idealTwo_267 : Ideal (𝓞 (ImagQuadField 267)) :=
  Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 267)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 1 1}

/-- Generator characterization of `idealTwo_267`. -/
theorem idealTwo_267_def (hsf : Squarefree 267) :
    idealTwo_267 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 267)), mkInt hsf 1 1} := by
  rw [idealTwo_267]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (3)`, and non-principality of
`idealTwo_267`. -/
theorem idealTwo_267_spec :
    idealTwo_267 ≠ ⊥ ∧
      idealTwo_267 * conjIdeal idealTwo_267 = Ideal.span {((3 : ℕ) : 𝓞 (ImagQuadField 267))} ∧
      ¬ idealTwo_267.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 3) (m := 1) (s := 1) (q := 23)
    (u := 8) (v := -1) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Complete classification of `𝔖₂₆₇(1)` and exact evaluation `g₂₆₇(1) = 4` over `ℚ(√(-267))`. -/
theorem case_267_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 267 (bundledModelUnaryLattice idealTwo_267_spec.1 (by decide) hr
        idealTwo_267_spec.2.1) ↔ 3 ≤ r ∧ r ∉ excl_267) ∧
    (∀ Λ : BundledUnaryLattice 267,
      IsInUnaryRepSet 267 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 267 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 3 ≤ r₂ ∧ r₂ ∉ excl_267 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 267 ((r₂ : ℚ) / (3 : ℚ))) (modelUnaryLattice idealTwo_267))) ∧
    gInvariantUnary 267 = 4 :=
  classNumberTwo_summary_ge28 (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 23) (u := 8) (v := -1) (w := 0) (by decide) (by decide) rfl
    idealTwo_267_spec.1 idealTwo_267_spec.2.1 idealTwo_267_spec.2.2
    (fun _ hr hmin hexcl ↦
      rep4_mod3_case (r₁ := 23) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide +kernel) hr hmin hexcl)
    (by decide +kernel)

/-- Exact unary `g`-invariant `g₂₆₇(1) = 4` for `ℚ(√(-267))`. -/
theorem gInvariantUnary_267 : gInvariantUnary 267 = 4 :=
  case_267_summary.2.2

end Case267

/-! ### Case `d = 403` (`ℚ(√(-403))`) -/

section Case403

/-- Excluded positive integers `r ≥ 11` for the non-principal ideal class over `ℚ(√(-403))`. -/
@[expose] def excl_403 : List ℕ :=
  [12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 30, 32, 34, 36, 38,
   40, 41, 43, 45, 47, 49, 51, 54, 56, 58, 60, 67, 69, 71, 80, 82]

/-- The non-principal ideal `𝔘₂ = (11, 6 + ω₄₀₃)` of `𝓞 (ℚ(√(-403)))`. -/
noncomputable def idealTwo_403 : Ideal (𝓞 (ImagQuadField 403)) :=
  Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 403)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 6 1}

/-- Generator characterization of `idealTwo_403`. -/
theorem idealTwo_403_def (hsf : Squarefree 403) :
    idealTwo_403 = Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 403)), mkInt hsf 6 1} := by
  rw [idealTwo_403]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (11)`, and non-principality of
`idealTwo_403`. -/
theorem idealTwo_403_spec :
    idealTwo_403 ≠ ⊥ ∧
      idealTwo_403 * conjIdeal idealTwo_403 = Ideal.span {((11 : ℕ) : 𝓞 (ImagQuadField 403))} ∧
      ¬ idealTwo_403.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 11) (m := 3) (s := 6) (q := 13)
    (u := 6) (v := -5) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private def shifts_403 : List (ℕ × ℤ × ℤ) :=
  [(89, 10, -3), (13, 7, -1), (124, -30, -2), (37, 3, -2), (137, -23, -3),
   (83, -1, -3), (73, -19, -2), (52, 14, -2), (31, -15, -1), (197, -34, -3)]

private def threeSqTbl_403 : List (ℕ × List (ℤ × ℤ)) :=
  [(15, [(-4, -1), (3, -2), (21, -3)]), (23, [(-4, -1), (7, -1), (2, -5)]),
   (28, [(3, -2), (24, -5)]), (31, [(-4, -1), (10, -3), (-9, -5)]),
   (39, [(-19, -2), (20, -6)]), (47, [(7, -1), (6, -4), (20, -6)]),
   (55, [(7, -1), (12, -8)]), (60, [(-19, -2), (1, -8)]),
   (63, [(10, -3), (-10, -8)]), (71, [(-30, -2), (-57, -6)]),
   (79, [(3, -2), (56, -8)]), (87, [(-13, -6), (-10, -8)]),
   (92, [(-1, -3), (-7, -10)]), (95, [(10, -3), (26, -10)])]

private def smallTbl_403 : List (ℕ × List (ℤ × ℤ)) :=
  [(26, [(7, -1), (7, -1)]), (39, [(7, -1), (7, -1), (7, -1)]),
   (50, [(7, -1), (3, -2)]), (61, [(-4, -1), (7, -1), (3, -2)]),
   (62, [(-15, -1), (-15, -1)]), (65, [(7, -1), (14, -2)]),
   (72, [(-4, -1), (-4, -1), (7, -1), (3, -2)]), (76, [(-4, -1), (7, -1), (14, -2)]),
   (78, [(7, -1), (7, -1), (14, -2)]), (87, [(7, -1), (3, -2), (3, -2)]),
   (90, [(-4, -1), (-4, -1), (-15, -1), (3, -2)]),
   (91, [(7, -1), (7, -1), (7, -1), (14, -2)]),
   (93, [(-15, -1), (-15, -1), (-15, -1)]),
   (98, [(-4, -1), (7, -1), (3, -2), (3, -2)]),
   (102, [(7, -1), (10, -3)]), (104, [(-15, -1), (-19, -2)]),
   (108, [(-4, -1), (-4, -1), (7, -1), (-19, -2)]),
   (109, [(7, -1), (7, -1), (-1, -3)]),
   (113, [(-4, -1), (7, -1), (10, -3)]), (114, [(-15, -1), (-1, -3)]),
   (115, [(-4, -1), (-15, -1), (-19, -2)]), (120, [(-15, -1), (10, -3)]),
   (126, [(3, -2), (10, -3)]), (129, [(-4, -1), (3, -2), (3, -2), (-8, -2)]),
   (131, [(-4, -1), (-15, -1), (10, -3)]),
   (142, [(-4, -1), (-4, -1), (-15, -1), (10, -3)]),
   (150, [(7, -1), (-23, -3)]), (153, [(7, -1), (7, -1), (-8, -2), (-1, -3)]),
   (160, [(-4, -1), (7, -1), (3, -2), (-12, -3)]), (164, [(7, -1), (-5, -4)]),
   (166, [(-1, -3), (-1, -3)]), (175, [(-4, -1), (7, -1), (-5, -4)]),
   (186, [(-15, -1), (-15, -1), (-30, -2)]), (201, [(-4, -1), (-19, -2), (21, -3)]),
   (214, [(-4, -1), (14, -2), (-5, -4)]), (274, [(-23, -3), (-23, -3)])]

/-- Complete classification of `𝔖₄₀₃(1)` and exact evaluation `g₄₀₃(1) = 4` over `ℚ(√(-403))`. -/
theorem case_403_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 403 (bundledModelUnaryLattice idealTwo_403_spec.1 (by decide) hr
        idealTwo_403_spec.2.1) ↔ 11 ≤ r ∧ r ∉ excl_403) ∧
    (∀ Λ : BundledUnaryLattice 403,
      IsInUnaryRepSet 403 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 403 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 11 ≤ r₂ ∧ r₂ ∉ excl_403 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 403 ((r₂ : ℚ) / (11 : ℚ))) (modelUnaryLattice idealTwo_403))) ∧
    gInvariantUnary 403 = 4 :=
  classNumberTwo_summary_tables (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 13) (u := 6) (v := -5) (w := 0) (by decide) (by decide) rfl
    idealTwo_403_spec.1 idealTwo_403_spec.2.1 idealTwo_403_spec.2.2
    (skipSeven := true) (shifts := shifts_403) (threeSqTbl := threeSqTbl_403)
    (smallTbl := smallTbl_403)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Exact unary `g`-invariant `g₄₀₃(1) = 4` for `ℚ(√(-403))`. -/
theorem gInvariantUnary_403 : gInvariantUnary 403 = 4 :=
  case_403_summary.2.2

end Case403

/-! ### Case `d = 427` (`ℚ(√(-427))`) -/

section Case427

/-- Excluded positive integers `r ≥ 7` for the non-principal ideal class over `ℚ(√(-427))`. -/
@[expose] def excl_427 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32,
   33, 36, 37, 39, 40, 43, 44, 46, 47, 50, 53, 54, 57, 60, 64, 67, 71, 74, 81, 88]

/-- The non-principal ideal `𝔘₂ = (7, 3 + ω₄₂₇)` of `𝓞 (ℚ(√(-427)))`. -/
noncomputable def idealTwo_427 : Ideal (𝓞 (ImagQuadField 427)) :=
  Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 427)),
    mkInt (squarefree_of_mem_classNumberTwoRadicands (by simp)) 3 1}

/-- Generator characterization of `idealTwo_427`. -/
theorem idealTwo_427_def (hsf : Squarefree 427) :
    idealTwo_427 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 427)), mkInt hsf 3 1} := by
  rw [idealTwo_427]

/-- Non-triviality, norm-product relation `𝔘₂ · 𝔘₂̄ = (7)`, and non-principality of
`idealTwo_427`. -/
theorem idealTwo_427_spec :
    idealTwo_427 ≠ ⊥ ∧
      idealTwo_427 * conjIdeal idealTwo_427 = Ideal.span {((7 : ℕ) : 𝓞 (ImagQuadField 427))} ∧
      ¬ idealTwo_427.IsPrincipal :=
  idealTwo_spec_of_data (hd_mem := by simp) (k := 7) (m := 2) (s := 3) (q := 17)
    (u := 5) (v := -2) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma rep_427 (r : ℕ) (hr : 0 < r) (hmin : 7 ≤ r) (hexcl : r ∉ excl_427) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord 427 7 3 1 (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt 427 (a ℓ) (b ℓ)) = (7 : ℤ) * (r : ℤ) := by
  have hlt : r % 7 < 7 := Nat.mod_lt r (by decide)
  match hm : r % 7 with
  | 0 => exact rep4_of_dvd (by decide) (by decide) hr hm 3
  | 1 =>
    exact rep4_of_const_twoT_sq_sq (c := 1) (e := -2) (a₁ := 3) (b₁ := 1) (rc := 61) (r₁ := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 2 =>
    exact rep4_of_const_twoT_twoT_sq (c := 3) (e := 1) (a₁ := 3) (b₁ := 1) (rc := 17) (r₁ := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 3 =>
    exact rep4_of_twoT_sq_sq (a₁ := 3) (b₁ := 1) (r₀ := 17)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 4 =>
    exact rep4_of_const_twoT_twoT_sq (c := 1) (e := -2) (a₁ := 3) (b₁ := 1) (rc := 61) (r₁ := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 5 =>
    exact rep4_of_four_sq (a₀ := 1) (b₀ := -2) (r₀ := 61)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | 6 =>
    exact rep4_of_twoT_twoT_sq (a₁ := 3) (b₁ := 1) (r₁ := 17)
      (by decide) (by decide) (by decide) (by decide +kernel) hmin hexcl hm
  | _ + 7 => omega

/-- Complete classification of `𝔖₄₂₇(1)` and exact evaluation `g₄₂₇(1) = 4` over `ℚ(√(-427))`. -/
theorem case_427_summary :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet 427 (bundledModelUnaryLattice idealTwo_427_spec.1 (by decide) hr
        idealTwo_427_spec.2.1) ↔ 7 ≤ r ∧ r ∉ excl_427) ∧
    (∀ Λ : BundledUnaryLattice 427,
      IsInUnaryRepSet 427 Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 427 (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ 7 ≤ r₂ ∧ r₂ ∉ excl_427 ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace 427 ((r₂ : ℚ) / (7 : ℚ))) (modelUnaryLattice idealTwo_427))) ∧
    gInvariantUnary 427 = 4 :=
  classNumberTwo_summary_ge28 (hd_mem := by simp) (by decide) (by decide) (by decide)
    (q := 17) (u := 5) (v := -2) (w := 0) (by decide) (by decide) rfl
    idealTwo_427_spec.1 idealTwo_427_spec.2.1 idealTwo_427_spec.2.2 rep_427 (by decide +kernel)

/-- Exact unary `g`-invariant `g₄₂₇(1) = 4` for `ℚ(√(-427))`. -/
theorem gInvariantUnary_427 : gInvariantUnary 427 = 4 :=
  case_427_summary.2.2

end Case427

end Papers.arxiv_2111_10825
