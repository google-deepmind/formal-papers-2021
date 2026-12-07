module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril and Sergey Kirgizov,
   "Lattice paths with a first return decomposition constrained by the maximal height of a
   pattern", arXiv:2110.02831 (v1), https://arxiv.org/abs/2110.02831. Original paper copyright
   (c) 2021 Jean-Luc Baril and Sergey Kirgizov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2110_02831.ConstrainedPaths
public import Papers.arxiv_2110_02831.ReversedComplementSymmetry

/-!
# Explicit Pattern Series and Repaired `DUU` Enumeration

Shared first-return series helpers, explicit rational fiber series for `π = UUD` (``)
and `π = UU` (with Motzkin series equivalence), and repaired `DUU` enumeration (``)
with path- and series-level counterexamples for `arXiv:2110.02831v2` (Section 3.1), proved under
standard Lean axioms.

## Source correspondence (`arXiv:2110.02831v2`)

- Section 3.1, `` (`π = UUD`, L402–421): `dyck_not_infix_uud_iff`,
  `dyck_uud_height_two_iff`, `dyckConstrainedFiberSeries_uud_two_functional_eq`,
  `uud_dyckConstrainedFiberSeries_package`, `dyckConstrainedSeries_uud_eq_motzkinSeries`.
- Section 3.1, `π = UU` Motzkin equivalence (Table 1, L452): `dyckConstrainedFiberSeries_uu_eq_uud`,
  `dyckConstrainedSeries_uu_eq_motzkinSeries`, `coeff_dyckConstrainedSeries_uu`.
- Section 3.1, `` (`π = DUU`, L423–443, repaired): `dyck_not_infix_duu_iff`,
  `dyck_duu_height_two_iff`, `dyckConstrainedFiberSeries_duu_two_functional_eq`,
  `one_sub_X_mul_dyckConstrainedFiberSeries_duu_two_functional_eq`,
  `duu_dyckConstrainedFiberSeries_repaired_package`, `duu_suffix_counterexample`,
  `dyckConstrainedFiberSeries_duu_two_ne_paper_claim`.

## Formalization Notes

In Section 3.1 (``, L423–443), for `π = DUU`, the proof writes
$P = U \alpha D U \beta D$, omitting $(UD)^k$ tails ($k \ge 0$) on the suffix (witnessed by
$P = UD \cdot UUDD \cdot UD$ at semilength `4`). The true series is $X^3 / (2X - 1)^2$ rather than
$X^3 (1 - X) / (2X - 1)^2$; the `DUU` table row (L456) matches the repaired series (`13` vs `12`).
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### Private unit, inverse, and first-return series helpers -/

private lemma isUnit_one_sub_X (R : Type*) [CommRing R] : IsUnit (1 - (X : R⟦X⟧)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

private lemma isUnit_uud_denom (R : Type*) [CommRing R] :
    IsUnit (((X : R⟦X⟧) - 1) * (X ^ 2 + X - 1)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

private lemma isUnit_two_mul_X_sub_one (R : Type*) [CommRing R] : IsUnit (2 * (X : R⟦X⟧) - 1) :=
  isUnit_iff_constantCoeff.mpr (by simp [isUnit_one.neg])

private lemma isUnit_duu_denom (R : Type*) [CommRing R] : IsUnit ((2 * (X : R⟦X⟧) - 1) ^ 2) :=
  (isUnit_two_mul_X_sub_one R).pow 2

private lemma eq_mul_ringInverse {α : Type*} [CommRing α] {d s num : α} (hd : IsUnit d)
    (h : d * s = num) : s = num * Ring.inverse d := by
  rw [← mul_one s, ← Ring.mul_inverse_cancel d hd, ← mul_assoc, mul_comm s d, h]

private lemma one_sub_X_mul_of_coeff_eq_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hc : ∀ n, coeff n f = 1) : (1 - X) * f = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub, hc, coeff_one]
  cases n with | zero => simp | succ m => simp [coeff_succ_X_mul, hc]

/-- Ground sawtooth Dyck path `(UD)^n` of semilength `n`. -/
def udPow : ℕ → SkewMotzkinPath
  | 0 => 0
  | n + 1 => SkewMotzkinPath.archUD 0 (udPow n)

/-- Base case `udPow 0 = 0`. -/
@[simp] theorem udPow_zero : udPow 0 = 0 := by unfold udPow; rfl

/-- Recursive step `udPow (n + 1) = archUD 0 (udPow n)`. -/
@[simp] theorem udPow_succ (n : ℕ) : udPow (n + 1) = SkewMotzkinPath.archUD 0 (udPow n) := by
  cases n <;> simp [udPow]

/-- Every `udPow n` is a Dyck path. -/
theorem isDyck_udPow : ∀ n, (udPow n).IsDyck
  | 0 => SkewMotzkinPath.isDyck_zero
  | n + 1 => (SkewMotzkinPath.isDyck_archUD 0 _).mpr ⟨SkewMotzkinPath.isDyck_zero, isDyck_udPow n⟩

/-- The semilength of `udPow n` equals `n`. -/
@[simp]
theorem semilength_udPow (n : ℕ) : (udPow n).semilength = n := by
  induction n <;> simp [udPow, *]

/-- Injectivity of `SkewMotzkinPath.archUD`. -/
theorem archUD_eq_archUD_iff {α₁ β₁ α₂ β₂ : SkewMotzkinPath} :
    SkewMotzkinPath.archUD α₁ β₁ = SkewMotzkinPath.archUD α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨fun h ↦ by simpa [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] using (congrArg
    SkewMotzkinPath.firstReturnEquiv h), fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩

/-- Left arch pattern-height lower bound
`(archUD α 0).patternHeight π ≤ (archUD α β).patternHeight π`. -/
theorem archUD_part_le (α β : SkewMotzkinPath) (π : List SkewMotzkinStep) :
    (SkewMotzkinPath.archUD α 0).patternHeight π ≤ (SkewMotzkinPath.archUD α β).patternHeight π :=
  (concat_patternHeight_aux (by simp : (SkewMotzkinPath.archUD α β).toList =
    (SkewMotzkinPath.archUD α 0).toList ++ β.toList) π).1

/-- Exact pattern-height preservation when the left arch achieves amplitude `r_π` and the right
suffix has height at most `r_π`. -/
theorem patternHeight_archUD_eq_amp {π : List SkewMotzkinStep} {α β : SkewMotzkinPath}
    (hα0 : (SkewMotzkinPath.archUD α 0).patternHeight π = patternAmplitude π)
    (hβ : β.patternHeight π ≤ patternAmplitude π) :
    (SkewMotzkinPath.archUD α β).patternHeight π = patternAmplitude π := by
  rcases concat_patternHeight_aux (by simp : (SkewMotzkinPath.archUD α β).toList =
    (SkewMotzkinPath.archUD α 0).toList ++ β.toList) π with ⟨hleA, _, hall⟩
  exact le_antisymm (SkewMotzkinPath.patternHeight_def _ _ ▸ Finset.sup_le fun i hi ↦ by
    rcases hall i hi with h | h | h <;> omega) (hα0 ▸ hleA)

/-- Singleton cardinality helper on a graded `SkewMotzkinPath` finset fiber. -/
theorem card_finset_filter_eq_one {T : SkewMotzkinPath → Prop}
    (F : Finset {P : SkewMotzkinPath // T P}) (ℓ : {P // T P} → ℕ) (n : ℕ)
    (hmem : ∀ Q, Q ∈ F ↔ ℓ Q = n) (P : {P // T P} → Prop) [DecidablePred P] (w : {P // T P})
    (hws : ℓ w = n) (hwP : P w) (huniq : ∀ Q : {P // T P}, ℓ Q = n → P Q → Q.1 = w.1) :
    (F.filter P).card = 1 :=
  Finset.card_eq_one.mpr ⟨w, by
    ext Q; simp only [Finset.mem_filter, hmem, Finset.mem_singleton]
    exact ⟨fun ⟨hs, hQ⟩ ↦ Subtype.ext (huniq Q hs hQ), fun h ↦ h ▸ ⟨hws, hwP⟩⟩⟩

/-- Singleton cardinality helper on a `DyckConstrainedPath` finset fiber. -/
theorem card_dyck_filter_eq_one (π : List SkewMotzkinStep) (n : ℕ)
    (P : DyckConstrainedPath π → Prop) [DecidablePred P] (w : DyckConstrainedPath π)
    (hws : w.1.semilength = n) (hwP : P w)
    (huniq : ∀ Q : DyckConstrainedPath π, Q.1.semilength = n → P Q → Q.1 = w.1) :
    (((finite_dyckConstrainedPath π n).toFinset).filter P).card = 1 :=
  card_finset_filter_eq_one _ (fun Q ↦ Q.1.semilength) n (fun _ ↦ by simp) P w hws hwP huniq

/-- When `0` is the unique height-`0` constrained path, the height-`0` fiber series equals `1`. -/
theorem fiberSeries_zero_eq_one {R : Type*} [Semiring R] {T : SkewMotzkinPath → Prop}
    (F : ℕ → Finset {P : SkewMotzkinPath // T P}) (ℓ : {P // T P} → ℕ) (π : List SkewMotzkinStep)
    {f : R⟦X⟧} (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n)
    (hf : ∀ n, coeff n f = (((F n).filter fun Q ↦ Q.1.patternHeight π = 0).card : R)) (h0T : T 0)
    (h0ℓ : ℓ ⟨0, h0T⟩ = 0) (h0u : ∀ Q : {P // T P}, ℓ Q = 0 → Q.1 = 0)
    (hpos : ∀ (m : ℕ) (Q : {P // T P}), ℓ Q = m + 1 → Q.1.patternHeight π ≠ 0) : f = 1 := by
  ext n; rw [hf, coeff_one]; cases n with
  | zero => rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, card_finset_filter_eq_one (F 0) ℓ 0
      (hmem 0) _ ⟨0, h0T⟩ h0ℓ (SkewMotzkinPath.patternHeight_zero π) fun Q hQ _ ↦ h0u Q hQ,
      Nat.cast_one]
  | succ m => simp [Finset.filter_eq_empty_iff.mpr fun Q hQ h0 ↦ hpos m Q ((hmem _ _).mp hQ) h0]

/-- Nonempty height-`0` coefficient extraction `coeff i (f - 1)`. -/
theorem coeff_fiberZero_sub_one {R : Type*} [CommRing R] {T : SkewMotzkinPath → Prop}
    (F : ℕ → Finset {P : SkewMotzkinPath // T P}) (ℓ : {P // T P} → ℕ) (π : List SkewMotzkinStep)
    {f : R⟦X⟧} (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n)
    (hf : ∀ n, coeff n f = (((F n).filter fun Q ↦ Q.1.patternHeight π = 0).card : R))
    (h0T : T 0) (h0ℓ : ℓ ⟨0, h0T⟩ = 0) (h0_iff : ∀ Q : {P // T P}, ℓ Q = 0 ↔ Q.1 = 0) (i : ℕ) :
    coeff i (f - 1) =
      (((F i).filter fun α ↦ α.1.patternHeight π = 0 ∧ α.1 ≠ 0).card : R) := by
  rw [map_sub, hf, coeff_one]; cases i with
  | zero =>
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, card_finset_filter_eq_one (F 0) ℓ 0 (hmem 0) _
      ⟨0, h0T⟩ h0ℓ (SkewMotzkinPath.patternHeight_zero π) (fun Q hs _ ↦ (h0_iff Q).mp hs),
      Finset.filter_eq_empty_iff.mpr fun Q hQ h ↦ h.2 ((h0_iff Q).mp ((hmem 0 Q).mp hQ)),
      Finset.card_empty, Nat.cast_zero, Nat.cast_one, sub_self]
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero]; congr 2; ext Q
    simp only [Finset.mem_filter, hmem]
    exact ⟨fun ⟨hs, h0⟩ ↦ ⟨hs, h0, fun hQ0 ↦ by have := (h0_iff Q).mpr hQ0; omega⟩,
      fun h ↦ ⟨h.1, h.2.1⟩⟩

/-- Nonempty height-`0` Dyck fiber series coefficients `coeff i (A_0(X) - 1)`. -/
theorem coeff_dyckFiberZero_sub_one {R : Type*} [CommRing R] (π : List SkewMotzkinStep)
    (i : ℕ) : coeff i (dyckConstrainedFiberSeries R π 0 - 1) =
      ((((finite_dyckConstrainedPath π i).toFinset).filter
        fun α ↦ α.1.patternHeight π = 0 ∧ α.1 ≠ 0).card : R) :=
  coeff_fiberZero_sub_one (fun n ↦ (finite_dyckConstrainedPath π n).toFinset)
    (fun Q ↦ Q.1.semilength) π (fun _ _ ↦ by simp) (coeff_dyckConstrainedFiberSeries R π 0)
    ⟨SkewMotzkinPath.isDyck_zero, isPatternHeightConstrained_zero π⟩ rfl
    (fun Q ↦ ⟨fun hs ↦ (SkewMotzkinPath.length_eq_zero_iff Q.1).mp
      (by rw [← Q.2.1.isSkewDyck.two_mul_semilength_eq_length, hs]), fun h ↦ by simp [h]⟩) i

/-- Binary first-return decomposition series identity `s = X ^ sh * f * g` on any graded
`SkewMotzkinPath` subtype. -/
theorem archOp_series_eq {R : Type*} [Semiring R] {T : SkewMotzkinPath → Prop}
    (F : ℕ → Finset {P : SkewMotzkinPath // T P}) (ℓ : {P // T P} → ℕ) (sh : ℕ)
    (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n) (P₀ PA PB : {P // T P} → Prop) [DecidablePred P₀]
    [DecidablePred PA] [DecidablePred PB]
    (op : ∀ α β : {P // T P}, PA α → PB β → SkewMotzkinPath)
    (hinj : ∀ α₁ β₁ hα₁ hβ₁ α₂ β₂ hα₂ hβ₂,
      op α₁ β₁ hα₁ hβ₁ = op α₂ β₂ hα₂ hβ₂ → α₁ = α₂ ∧ β₁ = β₂)
    (hfwd : ∀ α β (hα : PA α) (hβ : PB β), ∃ hT : T (op α β hα hβ),
      ℓ ⟨op α β hα hβ, hT⟩ = ℓ α + ℓ β + sh ∧ P₀ ⟨op α β hα hβ, hT⟩)
    (hbwd : ∀ P, P₀ P → ∃ (α β : {P // T P}) (hα : PA α) (hβ : PB β), P.1 = op α β hα hβ)
    {s f g : R⟦X⟧} (hs : ∀ n, coeff n s = (((F n).filter P₀).card : R))
    (hf : ∀ i, coeff i f = (((F i).filter PA).card : R))
    (hg : ∀ j, coeff j g = (((F j).filter PB).card : R)) : s = X ^ sh * f * g := by
  ext n; rw [hs, mul_assoc, coeff_X_pow_mul']; split_ifs with hn
  · let A i := (F i).filter PA; let B j := (F j).filter PB
    let U := (Finset.antidiagonal (n - sh)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
    have hcard : U.card = ((F n).filter P₀).card := Finset.card_bij
      (fun x hx ↦ let h := Finset.mem_product.mp (Finset.mem_sigma.mp hx).2
        ⟨_, (hfwd x.2.1 x.2.2 (Finset.mem_filter.mp h.1).2 (Finset.mem_filter.mp h.2).2).choose⟩)
      (fun ⟨_, ⟨α, β⟩⟩ hx ↦ by
        simp only [U, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, hmem] at hx ⊢
        exact ⟨by have hs := (hfwd α β hx.2.1.2 hx.2.2.2).choose_spec; omega,
          (hfwd α β hx.2.1.2 hx.2.2.2).choose_spec.2⟩)
      (fun ⟨_, ⟨α₁, β₁⟩⟩ hx₁ ⟨_, ⟨α₂, β₂⟩⟩ hx₂ heq ↦ by
        simp only [U, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, hmem] at hx₁ hx₂
        obtain ⟨rfl, rfl⟩ := hinj α₁ β₁ hx₁.2.1.2 hx₁.2.2.2 α₂ β₂ hx₂.2.1.2 hx₂.2.2.2
          (congrArg Subtype.val heq)
        exact congrArg (Sigma.mk · (α₁, β₁))
          (Prod.ext (hx₁.2.1.1.symm.trans hx₂.2.1.1) (hx₁.2.2.1.symm.trans hx₂.2.2.1)))
      (fun P hP ↦ by
        rcases Finset.mem_filter.mp hP with ⟨hPs, hP₀⟩
        rcases hbwd P hP₀ with ⟨α, β, hαP, hβP, hPeq⟩
        rcases hfwd α β hαP hβP with ⟨hT, hℓ, _⟩
        refine ⟨⟨(ℓ α, ℓ β), (α, β)⟩, ?_, Subtype.ext hPeq.symm⟩
        simp only [U, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, hmem]
        exact ⟨by rw [← show P = ⟨_, hT⟩ from Subtype.ext hPeq, (hmem n P).mp hPs] at hℓ; omega,
          ⟨trivial, hαP⟩, ⟨trivial, hβP⟩⟩)
    rw [coeff_mul, ← hcard, ← sum_antidiagonal_card_set (n - sh) A B, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [Nat.cast_mul, hf ab.1, hg ab.2]
  · simp [Finset.filter_eq_empty_iff.mpr fun P hP hP₀ ↦ by
      rcases hbwd P hP₀ with ⟨α, β, hαP, hβP, hPeq⟩
      rcases hfwd α β hαP hβP with ⟨hT, hℓ, _⟩
      have hPs := (hmem n P).mp hP; rw [show P = ⟨_, hT⟩ from Subtype.ext hPeq, hℓ] at hPs; omega]

/-- First-return `archUD` generating-series convolution identity `s = X ^ sh * f * g`. -/
theorem archUD_series_eq {R : Type*} [Semiring R] {T : SkewMotzkinPath → Prop}
    (F : ℕ → Finset {P : SkewMotzkinPath // T P}) (ℓ : {P // T P} → ℕ) (sh : ℕ)
    (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n) (P₀ PA PB : {P // T P} → Prop) [DecidablePred P₀]
    [DecidablePred PA] [DecidablePred PB]
    (hfwd : ∀ α β : {P // T P}, PA α → PB β → ∃ hT : T (SkewMotzkinPath.archUD α.1 β.1),
      ℓ ⟨SkewMotzkinPath.archUD α.1 β.1, hT⟩ = ℓ α + ℓ β + sh ∧
        P₀ ⟨SkewMotzkinPath.archUD α.1 β.1, hT⟩)
    (hbwd : ∀ P : {P // T P}, P₀ P →
      ∃ α β : {P // T P}, PA α ∧ PB β ∧ P.1 = SkewMotzkinPath.archUD α.1 β.1) {s f g : R⟦X⟧}
    (hs : ∀ n, coeff n s = (((F n).filter P₀).card : R))
    (hf : ∀ i, coeff i f = (((F i).filter PA).card : R))
    (hg : ∀ j, coeff j g = (((F j).filter PB).card : R)) : s = X ^ sh * f * g :=
  archOp_series_eq F ℓ sh hmem P₀ PA PB (fun α β _ _ ↦ SkewMotzkinPath.archUD α.1 β.1)
    (fun _ _ _ _ _ _ _ _ h ↦ let ⟨h₁, h₂⟩ := archUD_eq_archUD_iff.mp h
      ⟨Subtype.ext h₁, Subtype.ext h₂⟩) (fun α β hα hβ ↦ hfwd α β hα hβ)
    (fun P hP ↦ let ⟨α, β, hα, hβ, heq⟩ := hbwd P hP; ⟨α, β, hα, hβ, heq⟩) hs hf hg

/-- First-return `archUL` generating-series shift identity `s = X ^ 2 * f`. -/
theorem archUL_series_eq {R : Type*} [Semiring R] {T : SkewMotzkinPath → Prop}
    (F : ℕ → Finset {P : SkewMotzkinPath // T P}) (ℓ : {P // T P} → ℕ)
    (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n) (P₀ PA : {P // T P} → Prop) [DecidablePred P₀]
    [DecidablePred PA] (hne : ∀ α, PA α → α.1 ≠ 0)
    (hfwd : ∀ α (hα : PA α), ∃ hT : T (SkewMotzkinPath.archUL α.1 (hne α hα)),
      ℓ ⟨SkewMotzkinPath.archUL α.1 (hne α hα), hT⟩ = ℓ α + 2 ∧
        P₀ ⟨SkewMotzkinPath.archUL α.1 (hne α hα), hT⟩)
    (hbwd : ∀ P, P₀ P → ∃ (α : {P // T P}) (hα : α.1 ≠ 0), PA α ∧
      P.1 = SkewMotzkinPath.archUL α.1 hα) {s f : R⟦X⟧}
    (hs : ∀ n, coeff n s = (((F n).filter P₀).card : R))
    (hf : ∀ i, coeff i f = (((F i).filter PA).card : R)) : s = X ^ 2 * f := by
  ext n; rw [hs, coeff_X_pow_mul']; split_ifs with hn
  · have hcard : ((F (n - 2)).filter PA).card = ((F n).filter P₀).card := Finset.card_bij
      (fun α hα ↦ ⟨_, (hfwd α (Finset.mem_filter.mp hα).2).choose⟩)
      (fun α hα ↦ by
        simp only [Finset.mem_filter, hmem] at hα ⊢
        exact ⟨by have hs := (hfwd α hα.2).choose_spec; omega, (hfwd α hα.2).choose_spec.2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext <| by
        have h1 := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq)
        simp only [SkewMotzkinPath.firstReturnEquiv_archUL, Sum.inr.injEq, Sum.inl.injEq,
          Subtype.mk.injEq] at h1; exact h1)
      (fun P hP ↦ by
        rcases Finset.mem_filter.mp hP with ⟨hPs, hP₀⟩
        rcases hbwd P hP₀ with ⟨α, hαne, hαP, hPeq⟩
        rcases hfwd α hαP with ⟨hT, hℓ, _⟩
        refine ⟨α, Finset.mem_filter.mpr ⟨(hmem _ α).mpr ?_, hαP⟩, Subtype.ext hPeq.symm⟩
        have hPn := (hmem n P).mp hPs
        rw [show P = ⟨_, hT⟩ from Subtype.ext hPeq, hℓ] at hPn; omega)
    rw [← hcard, hf]
  · simp [Finset.filter_eq_empty_iff.mpr fun P hP hP₀ ↦ by
      rcases hbwd P hP₀ with ⟨α, _, hαP, hPeq⟩
      rcases hfwd α hαP with ⟨hT, hℓ, _⟩
      have hPn := (hmem n P).mp hP; rw [show P = ⟨_, hT⟩ from Subtype.ext hPeq, hℓ] at hPn; omega]

/-- First-return `archUD` convolution identity specialized to `DyckConstrainedPath π`. -/
theorem dyck_archUD_series_of_iff {R : Type*} [Semiring R] (π : List SkewMotzkinStep)
    (P₀ PA PB : SkewMotzkinPath → Prop) [DecidablePred fun P : DyckConstrainedPath π ↦ P₀ P.1]
    [DecidablePred fun α : DyckConstrainedPath π ↦ PA α.1]
    [DecidablePred fun β : DyckConstrainedPath π ↦ PB β.1]
    (hiff : ∀ P : SkewMotzkinPath, P.IsDyck → (IsPatternHeightConstrained π P ∧ P₀ P ↔
      ∃ α β, α.IsDyck ∧ β.IsDyck ∧ IsPatternHeightConstrained π α ∧ PA α ∧
        IsPatternHeightConstrained π β ∧ PB β ∧ P = SkewMotzkinPath.archUD α β)) {s f g : R⟦X⟧}
    (hs : ∀ n, coeff n s = ((((finite_dyckConstrainedPath π n).toFinset).filter
      fun P ↦ P₀ P.1).card : R)) (hf : ∀ i, coeff i f =
      ((((finite_dyckConstrainedPath π i).toFinset).filter fun α ↦ PA α.1).card : R))
    (hg : ∀ j, coeff j g =
      ((((finite_dyckConstrainedPath π j).toFinset).filter fun β ↦ PB β.1).card : R)) :
    s = X * f * g :=
  pow_one (X : R⟦X⟧) ▸ archUD_series_eq (fun n ↦ (finite_dyckConstrainedPath π n).toFinset)
    (fun P ↦ P.1.semilength) 1 (fun _ _ ↦ by simp) (fun P ↦ P₀ P.1) (fun α ↦ PA α.1)
    (fun β ↦ PB β.1)
    (fun α β hα hβ ↦ let h := (hiff _ ((SkewMotzkinPath.isDyck_archUD _ _).mpr
      ⟨α.2.1, β.2.1⟩)).mpr ⟨α.1, β.1, α.2.1, β.2.1, α.2.2, hα, β.2.2, hβ, rfl⟩
      ⟨⟨(SkewMotzkinPath.isDyck_archUD _ _).mpr ⟨α.2.1, β.2.1⟩, h.1⟩, by simp, h.2⟩)
    (fun P hP ↦ let ⟨α, β, ha, hb, hac, haP, hbc, hbP, heq⟩ :=
      (hiff P.1 P.2.1).mp ⟨P.2.2, hP⟩; ⟨⟨α, ha, hac⟩, ⟨β, hb, hbc⟩, haP, hbP, heq⟩) hs hf hg

/-- Coefficient formula for `partialSeriesSum (dyckConstrainedFiberSeries R π) k`. -/
theorem coeff_dyckPartialSeriesSum {R : Type*} [Semiring R] (π : List SkewMotzkinStep)
    (k j : ℕ) : coeff j (partialSeriesSum (dyckConstrainedFiberSeries R π) k) =
      ((((finite_dyckConstrainedPath π j).toFinset).filter
        fun β ↦ β.1.patternHeight π ≤ k).card : R) := by
  rw [funext (dyckConstrainedFiberSeries_def R π),
    coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-- Every nonempty Dyck path begins with an `up` step. -/
theorem dyck_toList_cons_up {α : SkewMotzkinPath} (hαd : α.IsDyck) (hα : α ≠ 0) :
    ∃ w, α.toList = .up :: w := by
  rcases (SkewMotzkinPath.isDyck_iff_firstReturn α).mp hαd with rfl | ⟨α₁, α₂, _, _, rfl⟩
  exacts [absurd rfl hα, ⟨α₁.toList ++ .down :: α₂.toList, by simp⟩]

/-- Equality of Dyck fiber series implies equality of total constrained Dyck series. -/
theorem dyckConstrainedSeries_congr {R : Type*} [Semiring R] {π₁ π₂ : List SkewMotzkinStep}
    (h : dyckConstrainedFiberSeries R π₁ = dyckConstrainedFiberSeries R π₂) :
    dyckConstrainedSeries R π₁ = dyckConstrainedSeries R π₂ := by
  ext n
  rcases exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R π₁ n with ⟨K₁, hK₁⟩
  rcases exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R π₂ n with ⟨K₂, hK₂⟩
  rw [← hK₁ (max K₁ K₂) (le_max_left _ _), h, hK₂ (max K₁ K₂) (le_max_right _ _)]

/-- Transfer of Motzkin-number coefficients from `ℤ⟦X⟧` to any semiring `R⟦X⟧`. -/
theorem coeff_dyck_of_eq_motzkinSeries {R : Type*} [Semiring R] {π : List SkewMotzkinStep}
    (h : dyckConstrainedSeries ℤ π = motzkinSeries ℤ) (n : ℕ) :
    coeff n (dyckConstrainedSeries R π) = (Nat.motzkin n : R) := by
  have hZ := congrArg (coeff n) h; rw [coeff_motzkinSeries, coeff_dyckConstrainedSeries] at hZ
  rw [coeff_dyckConstrainedSeries, Int.ofNat.inj hZ]

/-- Transfer of Dyck fiber-series integer coefficients from `ℤ⟦X⟧` to any semiring `R⟦X⟧`. -/
theorem coeff_dyck_fiber_eq_of_int {R : Type*} [Semiring R] {π : List SkewMotzkinStep}
    {k n c : ℕ} (hc : coeff n (dyckConstrainedFiberSeries ℤ π k) = c) :
    coeff n (dyckConstrainedFiberSeries R π k) = (c : R) := by
  rw [coeff_dyckConstrainedFiberSeries] at hc ⊢; rw [Int.ofNat.inj hc]

/-- When a unique `π`-avoiding path `w n` exists in every fiber `n`, the height-`0` series obeys
`(1 - X) * f = 1`. -/
theorem one_sub_X_mul_fiber_zero_of_unique {R : Type*} [CommRing R]
    {T : SkewMotzkinPath → Prop} (F : ℕ → Finset {P : SkewMotzkinPath // T P})
    (ℓ : {P // T P} → ℕ) (π : List SkewMotzkinStep) (hr : 1 ≤ patternAmplitude π)
    (w : ℕ → SkewMotzkinPath) (hw : ∀ n, T (w n)) (hl : ∀ n, ℓ ⟨w n, hw n⟩ = n)
    (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n) (hno : ∀ n, ¬ π <:+: (w n).toList)
    (huniq : ∀ n (Q : {P // T P}), ℓ Q = n → ¬ π <:+: Q.1.toList → Q.1 = w n) {f : R⟦X⟧}
    (hf : ∀ n, coeff n f = (((F n).filter fun Q ↦ Q.1.patternHeight π = 0).card : R)) :
    (1 - X) * f = 1 :=
  one_sub_X_mul_of_coeff_eq_one fun n ↦ by
    rw [hf, card_finset_filter_eq_one (F n) ℓ n (hmem n) _ ⟨w n, hw n⟩ (hl n)
      (SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (hno n)) fun Q hQs h0 ↦ huniq n Q hQs
        ((SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr).mp h0), Nat.cast_one]

/-- First-return characterization of $\mathcal{A}_{r_\pi}$ for Dyck paths when ground arches do
not create `π` (`¬ π <:+: α.toList → ¬ π <:+: (archUD α 0).toList`). -/
theorem dyck_height_eq_amp_of_archUD_zero {π : List SkewMotzkinStep}
    (hr1 : 1 ≤ patternAmplitude π)
    (h0_imp : ∀ α : SkewMotzkinPath,
      ¬ π <:+: α.toList → ¬ π <:+: (SkewMotzkinPath.archUD α 0).toList)
    {P : SkewMotzkinPath} (hP : P.IsDyck) :
    IsPatternHeightConstrained π P ∧ P.patternHeight π = patternAmplitude π ↔
      ∃ α β, α.IsDyck ∧ β.IsDyck ∧ ¬ π <:+: α.toList ∧ ¬ π <:+: β.toList ∧
        π <:+: (SkewMotzkinPath.archUD α β).toList ∧ P = SkewMotzkinPath.archUD α β := by
  rcases (SkewMotzkinPath.isDyck_iff_firstReturn P).mp hP with rfl | ⟨α, β, hαd, hβd, rfl⟩
  · rw [SkewMotzkinPath.patternHeight_zero]
    exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, _, _, _, h⟩ ↦
      absurd (congrArg SkewMotzkinPath.firstReturnEquiv h) (by simp)⟩
  · constructor
    · rintro ⟨hcon, hh⟩; rcases (isPatternHeightConstrained_archUD π α β).mp hcon with ⟨hβle, _, _⟩
      have hαno : ¬ π <:+: α.toList := fun hinf ↦ by
        have h1 := SkewMotzkinPath.patternAmplitude_add_one_le_patternHeight_archUD_zero hinf
        have h2 := archUD_part_le α β π; omega
      have harch0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (h0_imp α hαno)
      have hβno := (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix (P := β) hr1).mp (by omega)
      rw [SkewMotzkinPath.patternHeight_archUD_of_not_infix hαno hβno] at hh
      have hinf : π <:+: (SkewMotzkinPath.archUD α β).toList := by
        by_contra h; rw [ite_eq_right h] at hh; omega
      exact ⟨α, β, hαd, hβd, hαno, hβno, hinf, rfl⟩
    · rintro ⟨α', β', _, _, hαno, hβno, hinf, heq⟩
      rcases archUD_eq_archUD_iff.mp heq with ⟨rfl, rfl⟩
      have harch0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (h0_imp α hαno)
      have hβ0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hβno
      exact ⟨(isPatternHeightConstrained_archUD π α β).mpr
        ⟨by omega, isPatternHeightConstrained_of_not_infix hαno,
          isPatternHeightConstrained_of_not_infix hβno⟩, by
        rw [SkewMotzkinPath.patternHeight_archUD_of_not_infix hαno hβno,
          ite_eq_left hinf]⟩

/-- Polynomial-clearing helper transforming `mobiusD * S^2 + (mobiusC - mobiusB) * S - mobiusA = 0`
after scaling by `D`. -/
theorem clear_mobius_quadratic {R : Type*} [CommRing R] {p q u v S D Q U V : R}
    (hq : D * q = Q) (hu : D * u = U) (hv : D * v = V)
    (hquad : mobiusD p q u v * S ^ 2 + (mobiusC p q u v - mobiusB p q u v) * S -
      mobiusA p q u v = 0) :
    (p ^ 2 * D ^ 2 * (Q + V + U)) * S ^ 2 + ((-p ^ 2 * D * V * (Q + U + V) - D ^ 2 * Q * p -
      D ^ 2 * p * V - D ^ 3) + p * D * (p * Q + D) * (Q + V + U)) * S -
      (p ^ 2 * Q * V * (Q + U + V) - D * p * Q * U - D ^ 2 * U - D ^ 2 * V) = 0 := by
  rw [← hq, ← hu, ← hv]
  rw [mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def] at hquad
  linear_combination D ^ 3 * hquad

/-! ### Explicit Dyck series for `π = UUD` (``) and `π = UU` -/

private lemma uud_infix_archUD_of_isDyck_ne_zero : ∀ {α : SkewMotzkinPath}, α.IsDyck → α ≠ 0 →
    ∀ (β : SkewMotzkinPath), [.up, .up, .down] <:+: (SkewMotzkinPath.archUD α β).toList :=
  fun {α} ↦ SkewMotzkinPath.firstReturnInduction
    (motive := fun α ↦ α.IsDyck → α ≠ 0 → ∀ β,
      [.up, .up, .down] <:+: (SkewMotzkinPath.archUD α β).toList) (fun _ h _ ↦ absurd rfl h)
    (fun γ _ h _ _ ↦ absurd ((SkewMotzkinPath.isDyck_flatCons_iff γ).mp h) id)
    (fun α₁ α₂ ih _ hd _ β ↦ by
      by_cases hα₁ : α₁ = 0
      · subst hα₁; exact ⟨[], α₂.toList ++ .down :: β.toList, by simp⟩
      · exact (ih ((SkewMotzkinPath.isDyck_archUD α₁ α₂).mp hd).1 hα₁ α₂).trans
          ⟨[.up], .down :: β.toList, by simp⟩)
    (fun α₁ hne _ h _ _ ↦ absurd ((SkewMotzkinPath.isDyck_archUL_iff α₁ hne).mp h) id)
    (fun α₁ hne γ _ _ h _ _ ↦ absurd ((SkewMotzkinPath.isDyck_archULF_iff α₁ hne γ).mp h) id) α

/-- Containment of a pattern starting with `UU` in `archUD 0 β` reduces to containment in `β`. -/
theorem up_up_cons_infix_archUD_zero_iff (t : List SkewMotzkinStep)
    (β : SkewMotzkinPath) :
    (.up :: .up :: t) <:+: (SkewMotzkinPath.archUD 0 β).toList ↔ (.up :: .up :: t) <:+: β.toList :=
  ⟨fun ⟨u, v, heq⟩ ↦ match u with | [] | [_] => by simp at heq | _ :: _ :: u' => ⟨u', v, by
    simp only [SkewMotzkinPath.toList_archUD, SkewMotzkinPath.toList_zero, List.nil_append,
      List.cons_append, List.cons.injEq] at heq; simpa using heq.2.2⟩,
    fun ⟨u, v, heq⟩ ↦ ⟨.up :: .down :: u, v, by simp [← heq]⟩⟩

/-- First-return characterization of `UUD`-avoiding Dyck paths ($\mathcal{A}_0(UUD)$): a Dyck path
`P` avoids `[.up, .up, .down]` iff `P = 0` or `P = archUD 0 β` ($P = UD \beta$) for a
`UUD`-avoiding Dyck path `β`. -/
theorem dyck_not_infix_uud_iff {P : SkewMotzkinPath} (hP : P.IsDyck) :
    ¬ [.up, .up, .down] <:+: P.toList ↔
      P = 0 ∨ ∃ β, β.IsDyck ∧ ¬ [.up, .up, .down] <:+: β.toList ∧
        P = SkewMotzkinPath.archUD 0 β := by
  rcases (SkewMotzkinPath.isDyck_iff_firstReturn P).mp hP with rfl | ⟨α, β, hαd, hβd, rfl⟩
  · simp
  · refine ⟨fun hno ↦ Or.inr ?_, ?_⟩
    · obtain rfl : α = 0 :=
        by_contra fun hne ↦ hno (uud_infix_archUD_of_isDyck_ne_zero hαd hne β)
      exact ⟨β, hβd, fun h ↦ hno ((up_up_cons_infix_archUD_zero_iff [.down] β).mpr h), rfl⟩
    · rintro (h0 | ⟨β', _, hβ'no, heq⟩)
      · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv h0) (by simp)
      · rcases archUD_eq_archUD_iff.mp heq with ⟨rfl, rfl⟩
        exact fun h ↦ hβ'no ((up_up_cons_infix_archUD_zero_iff [.down] β).mp h)

/-- Every sawtooth Dyck path `udPow n = (UD)^n` avoids `UU` (`[.up, .up]`). -/
theorem not_uu_udPow : ∀ n : ℕ, ¬ [.up, .up] <:+: (udPow n).toList
  | 0 => by decide
  | n + 1 => by
    change ¬ [.up, .up] <:+: (SkewMotzkinPath.archUD 0 (udPow n)).toList
    rw [up_up_cons_infix_archUD_zero_iff []]; exact not_uu_udPow n

private lemma not_uud_udPow (n : ℕ) : ¬ [.up, .up, .down] <:+: (udPow n).toList :=
  fun h ↦ not_uu_udPow n (List.IsInfix.trans ⟨[], [.down], rfl⟩ h)

private lemma eq_udPow_of_dyck_not_uud : ∀ (n : ℕ) {P : SkewMotzkinPath}, P.IsDyck →
    P.semilength = n → ¬ [.up, .up, .down] <:+: P.toList → P = udPow n
  | 0, P, hP, hs, _ => (SkewMotzkinPath.length_eq_zero_iff P).mp
      (by rw [← hP.isSkewDyck.two_mul_semilength_eq_length, hs])
  | n + 1, P, hP, hs, hno => by
    rcases (dyck_not_infix_uud_iff hP).mp hno with rfl | ⟨β, hβd, hβno, rfl⟩
    · simp at hs
    · simp only [SkewMotzkinPath.semilength_archUD, SkewMotzkinPath.semilength_zero,
        zero_add] at hs
      rw [eq_udPow_of_dyck_not_uud n hβd (Nat.succ.inj hs) hβno]; rfl

/-- Any `UU`-avoiding Dyck path of semilength `n` equals `udPow n`. -/
theorem eq_udPow_of_dyck_not_uu {n : ℕ} {P : SkewMotzkinPath} (hP : P.IsDyck)
    (hs : P.semilength = n) (hno : ¬ [.up, .up] <:+: P.toList) : P = udPow n :=
  eq_udPow_of_dyck_not_uud n hP hs (fun h ↦ hno (List.IsInfix.trans ⟨[], [.down], rfl⟩ h))

/-- At every semilength `n : ℕ`, there is a unique `UUD`-avoiding Dyck path, so
`coeff n (dyckConstrainedFiberSeries R [.up, .up, .down] 0) = 1`. -/
theorem coeff_dyckConstrainedFiberSeries_uud_zero (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedFiberSeries R [.up, .up, .down] 0) = 1 := by
  rw [coeff_dyckConstrainedFiberSeries]
  rw [card_dyck_filter_eq_one [.up, .up, .down] n (fun Q ↦ Q.1.patternHeight [.up, .up, .down] = 0)
    ⟨udPow n, isDyck_udPow n, isPatternHeightConstrained_of_not_infix (not_uud_udPow n)⟩
    (semilength_udPow n) (SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (not_uud_udPow n))
    (fun Q hs h0 ↦ eq_udPow_of_dyck_not_uud n Q.2.1 hs
      ((SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix
        (by rw [patternAmplitude_uud]; omega)).mp h0)), Nat.cast_one]

/-- Cleared polynomial equation `(1 - X) * A_0(X) = 1` for `π = [.up, .up, .down]`. -/
theorem one_sub_X_mul_dyckConstrainedFiberSeries_uud_zero (R : Type*) [CommRing R] :
    (1 - X) * dyckConstrainedFiberSeries R [.up, .up, .down] 0 = 1 :=
  one_sub_X_mul_of_coeff_eq_one (coeff_dyckConstrainedFiberSeries_uud_zero R)

/-- Rational closed form `A_0(X) = Ring.inverse (1 - X)` for `π = [.up, .up, .down]`. -/
theorem dyckConstrainedFiberSeries_uud_zero (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.up, .up, .down] 0 = Ring.inverse (1 - X) := by
  simpa using eq_mul_ringInverse (isUnit_one_sub_X R)
    (one_sub_X_mul_dyckConstrainedFiberSeries_uud_zero R)

/-- Vanishing of the height-`1` Dyck fiber series `A_1(X) = 0` for `π = [.up, .up, .down]`. -/
@[simp, grind =]
theorem dyckConstrainedFiberSeries_uud_one (R : Type*) [Semiring R] :
    dyckConstrainedFiberSeries R [.up, .up, .down] 1 = 0 :=
  dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R le_rfl
    (by rw [patternAmplitude_uud]; omega)

/-- Generic first-return characterization of $\mathcal{A}_2$ for Dyck paths and any amplitude-`2`
pattern `π` whose occurrences appear in every nonempty prime arch `archUD α 0` and pass
transparently through `archUD 0 β`. -/
theorem dyck_amp_two_height_two_iff {π : List SkewMotzkinStep}
    (hr2 : patternAmplitude π = 2)
    (hinf_ne : ∀ {α : SkewMotzkinPath}, α.IsDyck → α ≠ 0 →
      π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (hzero_iff : ∀ β : SkewMotzkinPath,
      π <:+: (SkewMotzkinPath.archUD 0 β).toList ↔ π <:+: β.toList)
    {P : SkewMotzkinPath} (hP : P.IsDyck) :
    IsPatternHeightConstrained π P ∧ P.patternHeight π = 2 ↔
      ∃ α β, α.IsDyck ∧ β.IsDyck ∧ α ≠ 0 ∧ ¬ π <:+: α.toList ∧
        IsPatternHeightConstrained π β ∧ β.patternHeight π ≤ 2 ∧
        P = SkewMotzkinPath.archUD α β := by
  have hr1 : 1 ≤ patternAmplitude π := by omega
  rcases (SkewMotzkinPath.isDyck_iff_firstReturn P).mp hP with rfl | ⟨α, β, hαd, hβd, rfl⟩
  · rw [SkewMotzkinPath.patternHeight_zero]
    exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦
      absurd (congrArg SkewMotzkinPath.firstReturnEquiv h) (by simp)⟩
  · constructor
    · rintro ⟨hcon, hh⟩; rw [isPatternHeightConstrained_archUD] at hcon
      have harch_le := hh ▸ archUD_part_le α β π
      have hα_no : ¬ π <:+: α.toList := fun hinf ↦ by
        have := SkewMotzkinPath.patternAmplitude_add_one_le_patternHeight_archUD_zero hinf; omega
      have hα_ne : α ≠ 0 := by
        rintro rfl
        have h0_h : (SkewMotzkinPath.archUD 0 0).patternHeight π = 0 :=
          SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
            (by rw [hzero_iff]; rintro ⟨u, v, h⟩; cases π <;> simp_all)
        have hβ_no :=
          (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix (P := β) hr1).mp (by omega)
        rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
          (fun h ↦ hβ_no ((hzero_iff β).mp h))] at hh; omega
      exact ⟨α, β, hαd, hβd, hα_ne, hα_no, hcon.2.2, hcon.1.trans harch_le, rfl⟩
    · rintro ⟨α', β', hαd, _, hα_ne, hα_no, hβc, hβle, heq⟩
      rcases archUD_eq_archUD_iff.mp heq with ⟨rfl, rfl⟩
      have harch0 : (SkewMotzkinPath.archUD α 0).patternHeight π = 2 := by
        rw [SkewMotzkinPath.patternHeight_archUD_zero_of_not_infix hα_no,
          ite_eq_left_iff.mpr fun h ↦ absurd (hinf_ne hαd hα_ne) h, hr2]
      exact ⟨(isPatternHeightConstrained_archUD π α β).mpr
        ⟨harch0 ▸ hβle, isPatternHeightConstrained_of_not_infix hα_no, hβc⟩,
        (patternHeight_archUD_eq_amp (harch0.trans hr2.symm) (hβle.trans_eq hr2.symm)).trans hr2⟩

/-- First-return characterization of $\mathcal{A}_2$ for `π = [.up, .up, .down]`. -/
theorem dyck_uud_height_two_iff {P : SkewMotzkinPath} (hP : P.IsDyck) :
    IsPatternHeightConstrained [.up, .up, .down] P ∧ P.patternHeight [.up, .up, .down] = 2 ↔
      ∃ α β, α.IsDyck ∧ β.IsDyck ∧ α ≠ 0 ∧ ¬ [.up, .up, .down] <:+: α.toList ∧
        IsPatternHeightConstrained [.up, .up, .down] β ∧
        β.patternHeight [.up, .up, .down] ≤ 2 ∧ P = SkewMotzkinPath.archUD α β :=
  dyck_amp_two_height_two_iff patternAmplitude_uud
    (fun hαd hne ↦ uud_infix_archUD_of_isDyck_ne_zero hαd hne 0)
    (up_up_cons_infix_archUD_zero_iff [.down]) hP

private lemma dyck_amp_two_functional_eq {R : Type*} [CommRing R] {π : List SkewMotzkinStep}
    (hr2 : patternAmplitude π = 2)
    (hinf_ne : ∀ {α : SkewMotzkinPath}, α.IsDyck → α ≠ 0 →
      π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (hzero_iff : ∀ β : SkewMotzkinPath,
      π <:+: (SkewMotzkinPath.archUD 0 β).toList ↔ π <:+: β.toList) :
    dyckConstrainedFiberSeries R π 2 = X * (dyckConstrainedFiberSeries R π 0 - 1) *
      (dyckConstrainedFiberSeries R π 2 + dyckConstrainedFiberSeries R π 1 +
        dyckConstrainedFiberSeries R π 0) := by
  have hr1 : 1 ≤ patternAmplitude π := by omega
  rw [show dyckConstrainedFiberSeries R π 2 + dyckConstrainedFiberSeries R π 1 +
      dyckConstrainedFiberSeries R π 0 = partialSeriesSum (dyckConstrainedFiberSeries R π) 2 by
    rw [partialSeriesSum_succ, partialSeriesSum_succ, partialSeriesSum_zero]; ring]
  classical
  exact dyck_archUD_series_of_iff π (fun P ↦ P.patternHeight π = 2)
    (fun α ↦ α.patternHeight π = 0 ∧ α ≠ 0) (fun β ↦ β.patternHeight π ≤ 2)
    (fun P hP ↦ (dyck_amp_two_height_two_iff hr2 hinf_ne hzero_iff hP).trans
      ⟨fun ⟨α, β, ha, hb, hne, hno, hbc, hble, heq⟩ ↦ ⟨α, β, ha, hb,
        isPatternHeightConstrained_of_not_infix hno,
        ⟨SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hno, hne⟩, hbc, hble, heq⟩,
       fun ⟨α, β, ha, hb, _, ⟨hz, hne⟩, hbc, hble, heq⟩ ↦ ⟨α, β, ha, hb, hne,
        (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp hz, hbc, hble, heq⟩⟩)
    (coeff_dyckConstrainedFiberSeries R π 2) (coeff_dyckFiberZero_sub_one π)
    (coeff_dyckPartialSeriesSum π 2)

/-- Functional equation $A_2(X) = X (A_0(X) - 1) (A_2(X) + A_1(X) + A_0(X))$ for `UUD`. -/
theorem dyckConstrainedFiberSeries_uud_two_functional_eq (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.up, .up, .down] 2 =
      X * (dyckConstrainedFiberSeries R [.up, .up, .down] 0 - 1) *
        (dyckConstrainedFiberSeries R [.up, .up, .down] 2 +
          dyckConstrainedFiberSeries R [.up, .up, .down] 1 +
          dyckConstrainedFiberSeries R [.up, .up, .down] 0) :=
  dyck_amp_two_functional_eq patternAmplitude_uud
    (fun hαd hne ↦ uud_infix_archUD_of_isDyck_ne_zero hαd hne 0)
    (up_up_cons_infix_archUD_zero_iff [.down])

private lemma solve_uud_like_functional_eq {R : Type*} [CommRing R] {A₀ A₂ : R⟦X⟧}
    (h0 : (1 - X) * A₀ = 1) (hfe : A₂ = X * (A₀ - 1) * (A₂ + 0 + A₀)) :
    ((X - 1) * (X ^ 2 + X - 1)) * A₂ = X ^ 2 := by
  have h1 : (1 - X) ^ 2 * A₂ = X * ((1 - X) * A₀ - (1 - X)) * ((1 - X) * A₂ + (1 - X) * A₀) := by
    linear_combination (1 - X) ^ 2 * hfe
  rw [h0] at h1; linear_combination h1

/-- Cleared polynomial equation `((X - 1) * (X ^ 2 + X - 1)) * A_2(X) = X ^ 2` for `UUD`. -/
theorem mul_dyckConstrainedFiberSeries_uud_two (R : Type*) [CommRing R] :
    ((X - 1) * (X ^ 2 + X - 1)) * dyckConstrainedFiberSeries R [.up, .up, .down] 2 = X ^ 2 :=
  solve_uud_like_functional_eq (one_sub_X_mul_dyckConstrainedFiberSeries_uud_zero R)
    (by simpa using dyckConstrainedFiberSeries_uud_two_functional_eq R)

/-- Rational closed form `A_2(X) = X ^ 2 * Ring.inverse ((X - 1) * (X ^ 2 + X - 1))` for `UUD`. -/
theorem dyckConstrainedFiberSeries_uud_two (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.up, .up, .down] 2 =
      X ^ 2 * Ring.inverse ((X - 1) * (X ^ 2 + X - 1)) :=
  eq_mul_ringInverse (isUnit_uud_denom R) (mul_dyckConstrainedFiberSeries_uud_two R)

/-- Complete `π = [.up, .up, .down]` anchor package over any commutative ring `R`. -/
theorem uud_dyckConstrainedFiberSeries_package (R : Type*) [CommRing R] :
    patternAmplitude [.up, .up, .down] = 2 ∧
      dyckConstrainedFiberSeries R [.up, .up, .down] 2 =
        X ^ 2 * Ring.inverse ((X - 1) * (X ^ 2 + X - 1)) ∧
      dyckConstrainedFiberSeries R [.up, .up, .down] 1 = 0 ∧
      dyckConstrainedFiberSeries R [.up, .up, .down] 0 = Ring.inverse (1 - X) :=
  ⟨patternAmplitude_uud, dyckConstrainedFiberSeries_uud_two R,
    dyckConstrainedFiberSeries_uud_one R, dyckConstrainedFiberSeries_uud_zero R⟩

/-- Over any commutative ring `R`, `dyckConstrainedSeries R [.up, .up, .down]` equals
`motzkinSeries R` (OEIS A001006). -/
@[simp]
theorem dyckConstrainedSeries_uud_eq_motzkinSeries (R : Type*) [CommRing R] :
    dyckConstrainedSeries R [.up, .up, .down] = motzkinSeries R := by
  let Δ : R⟦X⟧ := (X - 1) * (X ^ 2 + X - 1)
  have hrec : IsAnchoredMobiusRecurrence 2 X 0 (dyckConstrainedFiberSeries R [.up, .up, .down]) :=
    by simpa [patternAmplitude_uud] using
      isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le R (π := [.up, .up, .down])
        (by rw [patternAmplitude_uud]; omega)
  have hq := mobius_quadratic_eq_zero constantCoeff_X hrec
    (exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R [.up, .up, .down])
  rw [show partialSeriesSum (dyckConstrainedFiberSeries R [.up, .up, .down]) 2 -
      dyckConstrainedFiberSeries R [.up, .up, .down] 2 =
      dyckConstrainedFiberSeries R [.up, .up, .down] 0 by
    rw [partialSeriesSum_succ, partialSeriesSum_succ, partialSeriesSum_zero,
      dyckConstrainedFiberSeries_uud_one R]; ring] at hq
  have hc := clear_mobius_quadratic (D := Δ) (mul_zero _)
    (mul_dyckConstrainedFiberSeries_uud_two R)
    (show Δ * dyckConstrainedFiberSeries R [.up, .up, .down] 0 = 1 - X - X ^ 2 by
      dsimp [Δ]; linear_combination (1 - X - X ^ 2) *
        one_sub_X_mul_dyckConstrainedFiberSeries_uud_zero R) hq
  have hm := (((isUnit_uud_denom R).pow 2).mul (isUnit_one_sub_X R)).mul_right_eq_zero.mp
    (show Δ ^ 2 * (1 - X) * (X ^ 2 * (dyckConstrainedSeries R [.up, .up, .down]) ^ 2 +
        (X - 1) * dyckConstrainedSeries R [.up, .up, .down] + 1) = 0 by
      dsimp [Δ] at hc ⊢; linear_combination hc)
  exact eq_motzkinSeries_iff.mpr (by linear_combination hm)

/-- Over any semiring `R`, `[X^n] dyckConstrainedSeries R [.up, .up, .down] = Nat.motzkin n`. -/
theorem coeff_dyckConstrainedSeries_uud (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedSeries R [.up, .up, .down]) = (Nat.motzkin n : R) :=
  coeff_dyck_of_eq_motzkinSeries (dyckConstrainedSeries_uud_eq_motzkinSeries ℤ) n

/-- Vertical amplitude of `π = [.up, .up]` ($UU$) equals `2`. -/
@[simp, grind =]
theorem patternAmplitude_uu : patternAmplitude [.up, .up] = 2 := by decide

/-- Over any commutative ring `R`, `dyckConstrainedFiberSeries R [.up, .up]` equals
`dyckConstrainedFiberSeries R [.up, .up, .down]`. -/
theorem dyckConstrainedFiberSeries_uu_eq_uud (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.up, .up] = dyckConstrainedFiberSeries R [.up, .up, .down] := by
  have hr_uu : 1 ≤ patternAmplitude [.up, .up] := by rw [patternAmplitude_uu]; omega
  have hr_uud : 1 ≤ patternAmplitude [.up, .up, .down] := by rw [patternAmplitude_uud]; omega
  have h0_eq : dyckConstrainedFiberSeries R [.up, .up] 0 =
      dyckConstrainedFiberSeries R [.up, .up, .down] 0 := by
    ext n; rw [coeff_dyckConstrainedFiberSeries_uud_zero, coeff_dyckConstrainedFiberSeries]
    rw [card_dyck_filter_eq_one [.up, .up] n (fun Q ↦ Q.1.patternHeight [.up, .up] = 0)
      ⟨udPow n, isDyck_udPow n, isPatternHeightConstrained_of_not_infix (not_uu_udPow n)⟩
      (semilength_udPow n) (SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (not_uu_udPow n))
      (fun Q hs h0 ↦ eq_udPow_of_dyck_not_uu Q.2.1 hs
        ((SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr_uu).mp h0)), Nat.cast_one]
  have h1_uu : dyckConstrainedFiberSeries R [.up, .up] 1 = 0 :=
    dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R le_rfl
      (by rw [patternAmplitude_uu]; omega)
  have hrec_uu :=
    isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le R (π := [.up, .up]) hr_uu
  have hrec_uud :=
    isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le R
      (π := [.up, .up, .down]) hr_uud
  rw [patternAmplitude_uu] at hrec_uu; rw [patternAmplitude_uud] at hrec_uud
  refine eq_of_isAnchoredMobiusRecurrence constantCoeff_X hrec_uu hrec_uud fun i hi ↦ ?_
  rcases i with _ | _ | _ | _
  · exact h0_eq
  · rw [h1_uu, dyckConstrainedFiberSeries_uud_one]
  · have hfe := dyck_amp_two_functional_eq (R := R) patternAmplitude_uu
      (fun hαd hne ↦ let ⟨w, hw⟩ := dyck_toList_cons_up hαd hne; ⟨[], w ++ [.down], by simp [hw]⟩)
      (up_up_cons_infix_archUD_zero_iff [])
    exact (eq_mul_ringInverse (isUnit_uud_denom R) (solve_uud_like_functional_eq
      (one_sub_X_mul_dyckConstrainedFiberSeries_uud_zero R)
      (by simpa [h0_eq, h1_uu] using hfe))).trans (dyckConstrainedFiberSeries_uud_two R).symm
  · omega

/-- Over any commutative ring `R`, `dyckConstrainedSeries R [.up, .up]` equals `motzkinSeries R`. -/
@[simp]
theorem dyckConstrainedSeries_uu_eq_motzkinSeries (R : Type*) [CommRing R] :
    dyckConstrainedSeries R [.up, .up] = motzkinSeries R :=
  (dyckConstrainedSeries_congr (dyckConstrainedFiberSeries_uu_eq_uud R)).trans
    (dyckConstrainedSeries_uud_eq_motzkinSeries R)

/-- Over any semiring `R`, `[X^n] dyckConstrainedSeries R [.up, .up] = Nat.motzkin n`. -/
theorem coeff_dyckConstrainedSeries_uu (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedSeries R [.up, .up]) = (Nat.motzkin n : R) :=
  coeff_dyck_of_eq_motzkinSeries (dyckConstrainedSeries_uu_eq_motzkinSeries ℤ) n

/-! ### Repaired Dyck series for `π = DUU` (``) and counterexamples -/

/-- Vertical amplitude of `π = [.down, .up, .up]` ($DUU$) equals `2`. -/
@[simp, grind =]
theorem patternAmplitude_duu : patternAmplitude [.down, .up, .up] = 2 := by decide

/-- Containment of `.down :: .up :: w` (when `.down ∉ w`) in `archUD α β` splits across `α`,
the suffix prefix `.up :: w`, and `β`. -/
theorem down_up_cons_infix_archUD_iff (w : List SkewMotzkinStep)
    (hw : ∀ s ∈ w, s ≠ .down) (α β : SkewMotzkinPath) :
    (.down :: .up :: w) <:+: (SkewMotzkinPath.archUD α β).toList ↔
      (.down :: .up :: w) <:+: α.toList ∨ (∃ v, β.toList = (.up :: w) ++ v) ∨
        (.down :: .up :: w) <:+: β.toList := by
  constructor
  · rintro ⟨u, v, heq⟩; rw [SkewMotzkinPath.toList_archUD] at heq
    cases u with
    | nil => simp at heq
    | cons _ u' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1 : (u' ++ (.down :: .up :: w)) ++ v = α.toList ++ (.down :: β.toList) := by
        simpa [List.append_assoc] using heq.2
      rcases List.append_eq_append_iff.mp h1 with ⟨t, hα, _⟩ | ⟨t, hu', hδ⟩
      · exact Or.inl ⟨u', t, hα.symm⟩
      · rcases List.append_eq_append_iff.mp hu' with ⟨r, hα, hr⟩ | ⟨r, _, ht⟩
        · cases r with
          | nil =>
            simp only [List.nil_append] at hr; subst hr
            simp only [List.cons_append, List.cons.injEq] at hδ; exact Or.inr (Or.inl ⟨v, hδ.2⟩)
          | cons head r' =>
            simp only [List.cons_append, List.cons.injEq] at hr
            rcases hr with ⟨rfl, hr2⟩
            cases t with
            | nil =>
              simp only [List.append_nil] at hr2
              exact Or.inl ⟨u', [], by simpa [← hr2] using hα.symm⟩
            | cons y t' =>
              simp only [List.cons_append, List.cons.injEq] at hδ
              rcases hδ with ⟨rfl, _⟩
              have hm : .down ∈ .up :: w := by rw [hr2]; simp
              simp only [List.mem_cons, reduceCtorEq, false_or] at hm
              exact absurd rfl (hw .down hm)
        · subst ht; cases r with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hδ
            exact Or.inr (Or.inl ⟨v, hδ.2⟩)
          | cons _ r' =>
            simp only [List.cons_append, List.cons.injEq] at hδ
            exact Or.inr (Or.inr ⟨r', v, hδ.2.symm⟩)
  · rintro (⟨u, v, heq⟩ | ⟨v, hv⟩ | ⟨u, v, heq⟩)
    · exact List.IsInfix.trans ⟨u, v, heq⟩ ⟨[.up], .down :: β.toList, by simp⟩
    · exact ⟨.up :: α.toList, v, by simp [hv]⟩
    · exact ⟨.up :: (α.toList ++ .down :: u), v, by simp [← heq]⟩

private lemma duu_infix_archUD_iff (α δ : SkewMotzkinPath) :
    [.down, .up, .up] <:+: (SkewMotzkinPath.archUD α δ).toList ↔
      [.down, .up, .up] <:+: α.toList ∨ (∃ w, δ.toList = .up :: .up :: w) ∨
        [.down, .up, .up] <:+: δ.toList :=
  down_up_cons_infix_archUD_iff [.up] (by simp) α δ

private lemma duu_infix_archUD_zero_iff (α : SkewMotzkinPath) :
    [.down, .up, .up] <:+: (SkewMotzkinPath.archUD α 0).toList ↔
      [.down, .up, .up] <:+: α.toList := by
  rw [duu_infix_archUD_iff]; simp

private lemma dyck_uu_infix_imp_cons_or_duu :
    ∀ {δ : SkewMotzkinPath}, δ.IsDyck → [.up, .up] <:+: δ.toList →
      (∃ w, δ.toList = .up :: .up :: w) ∨ [.down, .up, .up] <:+: δ.toList :=
  fun {δ} ↦ SkewMotzkinPath.firstReturnInduction
    (motive := fun δ ↦ δ.IsDyck → [.up, .up] <:+: δ.toList →
      (∃ w, δ.toList = .up :: .up :: w) ∨ [.down, .up, .up] <:+: δ.toList)
    (fun _ h ↦ by simp at h)
    (fun γ _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_flatCons_iff γ).mp h) id)
    (fun δ₁ δ₂ _ ih₂ hd hinf ↦ by
      rcases (SkewMotzkinPath.isDyck_archUD δ₁ δ₂).mp hd with ⟨hd₁, hd₂⟩
      by_cases hδ₁ : δ₁ = 0
      · subst hδ₁
        rcases ih₂ hd₂ ((up_up_cons_infix_archUD_zero_iff [] δ₂).mp hinf) with ⟨w, hw⟩ | hduu
        · exact Or.inr ⟨[.up], w, by simp [hw]⟩
        · exact Or.inr (hduu.trans ⟨[.up, .down], [], by simp⟩)
      · rcases dyck_toList_cons_up hd₁ hδ₁ with ⟨w, hw⟩
        exact Or.inl ⟨w ++ .down :: δ₂.toList, by simp [hw]⟩)
    (fun α hne _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_archUL_iff α hne).mp h) id)
    (fun α hne γ _ _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_archULF_iff α hne γ).mp h) id) δ

/-- First-return characterization of `DUU`-avoiding Dyck paths ($\mathcal{A}_0(DUU)$): a Dyck path
`P` avoids `[.down, .up, .up]` iff `P = 0` or `P = archUD α δ` ($P = U \alpha D \delta$) where
`α` is a `DUU`-avoiding Dyck path and `δ` is a `UU`-avoiding Dyck path. -/
theorem dyck_not_infix_duu_iff {P : SkewMotzkinPath} (hP : P.IsDyck) :
    ¬ [.down, .up, .up] <:+: P.toList ↔
      P = 0 ∨ ∃ α δ, α.IsDyck ∧ δ.IsDyck ∧
        ¬ [.down, .up, .up] <:+: α.toList ∧ ¬ [.up, .up] <:+: δ.toList ∧
        P = SkewMotzkinPath.archUD α δ := by
  rcases (SkewMotzkinPath.isDyck_iff_firstReturn P).mp hP with rfl | ⟨α, δ, hαd, hδd, rfl⟩
  · simp
  · refine ⟨fun hno ↦ Or.inr ?_, ?_⟩
    · rw [duu_infix_archUD_iff] at hno
      exact ⟨α, δ, hαd, hδd, fun h ↦ hno (Or.inl h), fun h ↦
        (dyck_uu_infix_imp_cons_or_duu hδd h).elim
          (fun hc ↦ hno (Or.inr (Or.inl hc))) (fun hd ↦ hno (Or.inr (Or.inr hd))), rfl⟩
    · rintro (h0 | ⟨α', δ', _, _, hαno, hδno, heq⟩)
      · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv h0) (by simp)
      · rcases archUD_eq_archUD_iff.mp heq with ⟨rfl, rfl⟩
        rw [duu_infix_archUD_iff]; rintro (h | ⟨w, hw⟩ | h)
        · exact hαno h
        · exact hδno ⟨[], w, by simp [hw]⟩
        · exact hδno (List.IsInfix.trans ⟨[.down], [], rfl⟩ h)

private lemma coeff_dyckConstrainedFiberSeries_uu_zero (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedFiberSeries R [.up, .up] 0) = 1 := by
  have hZ : coeff n (dyckConstrainedFiberSeries ℤ [.up, .up] 0) = (1 : ℕ) := by
    rw [dyckConstrainedFiberSeries_uu_eq_uud ℤ, coeff_dyckConstrainedFiberSeries_uud_zero]; simp
  exact (coeff_dyck_fiber_eq_of_int (R := R) (c := 1) hZ).trans Nat.cast_one

private lemma one_sub_X_mul_dyckConstrainedFiberSeries_uu_zero (R : Type*) [CommRing R] :
    (1 - X) * dyckConstrainedFiberSeries R [.up, .up] 0 = 1 :=
  one_sub_X_mul_of_coeff_eq_one (coeff_dyckConstrainedFiberSeries_uu_zero R)

/-- First-return functional equation $A_0(X) = 1 + X A_0(X) A_0^{(UU)}(X)$ for `DUU`. -/
theorem dyckConstrainedFiberSeries_duu_zero_functional_eq (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.down, .up, .up] 0 =
      1 + X * dyckConstrainedFiberSeries R [.down, .up, .up] 0 *
        dyckConstrainedFiberSeries R [.up, .up] 0 := by
  classical
  have hr1 : 1 ≤ patternAmplitude [.down, .up, .up] := by rw [patternAmplitude_duu]; omega
  suffices hsub : dyckConstrainedFiberSeries R [.down, .up, .up] 0 - 1 =
      X * dyckConstrainedFiberSeries R [.down, .up, .up] 0 *
        dyckConstrainedFiberSeries R [.up, .up] 0 by linear_combination hsub
  refine dyck_archUD_series_of_iff [.down, .up, .up]
    (fun P ↦ P.patternHeight [.down, .up, .up] = 0 ∧ P ≠ 0)
    (fun α ↦ α.patternHeight [.down, .up, .up] = 0) (fun δ ↦ ¬ [.up, .up] <:+: δ.toList)
    (fun P hP ↦ ?_) (coeff_dyckFiberZero_sub_one [.down, .up, .up])
    (coeff_dyckConstrainedFiberSeries R [.down, .up, .up] 0) (fun j ↦ ?_)
  · rw [← and_assoc, isPatternHeightConstrained_and_patternHeight_eq_zero_iff hr1]
    refine ⟨fun ⟨hno, hne⟩ ↦ ?_, ?_⟩
    · rcases (dyck_not_infix_duu_iff hP).mp hno with rfl | ⟨α, δ, ha, hd, hαno, hδno, heq⟩
      · exact absurd rfl hne
      · have hδduu : ¬ [.down, .up, .up] <:+: δ.toList :=
          fun h ↦ hδno (List.IsInfix.trans ⟨[.down], [], rfl⟩ h)
        exact ⟨α, δ, ha, hd, isPatternHeightConstrained_of_not_infix hαno,
          SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hαno,
          isPatternHeightConstrained_of_not_infix hδduu, hδno, heq⟩
    · rintro ⟨α, δ, hαd, hδd, _, hα0, _, hδno, rfl⟩
      have hαno := (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp hα0
      exact ⟨(dyck_not_infix_duu_iff hP).mpr (Or.inr ⟨α, δ, hαd, hδd, hαno, hδno, rfl⟩),
        SkewMotzkinPath.archUD_ne_zero α δ⟩
  · rw [coeff_dyckConstrainedFiberSeries_uu_zero,
      card_dyck_filter_eq_one [.down, .up, .up] j (fun δ ↦ ¬ [.up, .up] <:+: δ.1.toList)
        ⟨udPow j, isDyck_udPow j, isPatternHeightConstrained_of_not_infix
          fun h ↦ not_uu_udPow j (List.IsInfix.trans ⟨[.down], [], rfl⟩ h)⟩
        (semilength_udPow j) (not_uu_udPow j)
        (fun Q hs hno ↦ eq_udPow_of_dyck_not_uu Q.2.1 hs hno), Nat.cast_one]

/-- Cleared polynomial equation `(2 * X - 1) * A_0(X) = X - 1` for `π = [.down, .up, .up]`. -/
theorem mul_dyckConstrainedFiberSeries_duu_zero (R : Type*) [CommRing R] :
    (2 * X - 1) * dyckConstrainedFiberSeries R [.down, .up, .up] 0 = X - 1 := by
  have h1 : (1 - X) * dyckConstrainedFiberSeries R [.down, .up, .up] 0 =
      (1 - X) + X * dyckConstrainedFiberSeries R [.down, .up, .up] 0 *
        ((1 - X) * dyckConstrainedFiberSeries R [.up, .up] 0) := by
    linear_combination (1 - X) * dyckConstrainedFiberSeries_duu_zero_functional_eq R
  rw [one_sub_X_mul_dyckConstrainedFiberSeries_uu_zero R] at h1; linear_combination -h1

/-- Rational closed form `A_0(X) = (X - 1) * Ring.inverse (2 * X - 1)` for `DUU`. -/
theorem dyckConstrainedFiberSeries_duu_zero (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.down, .up, .up] 0 = (X - 1) * Ring.inverse (2 * X - 1) :=
  eq_mul_ringInverse (isUnit_two_mul_X_sub_one R) (mul_dyckConstrainedFiberSeries_duu_zero R)

/-- Vanishing of the height-`1` Dyck fiber series `A_1(X) = 0` for `π = [.down, .up, .up]`. -/
@[simp, grind =]
theorem dyckConstrainedFiberSeries_duu_one (R : Type*) [Semiring R] :
    dyckConstrainedFiberSeries R [.down, .up, .up] 1 = 0 :=
  dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R le_rfl
    (by rw [patternAmplitude_duu]; omega)

/-- First-return characterization of $\mathcal{A}_2$ for `π = [.down, .up, .up]` ($DUU$): a Dyck
path `P` belongs to $\mathcal{A}_2(DUU)$ iff `P = archUD α γ` ($P = U \alpha D \gamma$) where
`α` and `γ` are `DUU`-avoiding Dyck paths and `γ` contains `[.up, .up]`. -/
theorem dyck_duu_height_two_iff {P : SkewMotzkinPath} (hP : P.IsDyck) :
    IsPatternHeightConstrained [.down, .up, .up] P ∧
        P.patternHeight [.down, .up, .up] = 2 ↔
      ∃ α γ, α.IsDyck ∧ γ.IsDyck ∧ ¬ [.down, .up, .up] <:+: α.toList ∧
        ¬ [.down, .up, .up] <:+: γ.toList ∧ [.up, .up] <:+: γ.toList ∧
        P = SkewMotzkinPath.archUD α γ := by
  rw [← patternAmplitude_duu, dyck_height_eq_amp_of_archUD_zero
    (by rw [patternAmplitude_duu]; omega) (fun α h ↦ by rwa [duu_infix_archUD_zero_iff]) hP]
  refine exists₂_congr fun α γ ↦ and_congr_right fun _ ↦ and_congr_right fun hγd ↦
    and_congr_right fun hαno ↦ and_congr_right fun hγno ↦ and_congr_left fun _ ↦ ?_
  rw [duu_infix_archUD_iff]
  exact ⟨fun h ↦ h.elim (absurd · hαno)
      (·.elim (fun ⟨w, hw⟩ ↦ ⟨[], w, by simp [hw]⟩) (absurd · hγno)),
    fun h ↦ (dyck_uu_infix_imp_cons_or_duu hγd h).elim (Or.inr ∘ Or.inl) (absurd · hγno)⟩

private lemma coeff_duu_zero_sub_uu_zero (R : Type*) [CommRing R] (j : ℕ) :
    coeff j (dyckConstrainedFiberSeries R [.down, .up, .up] 0 -
      dyckConstrainedFiberSeries R [.up, .up] 0) =
      ((((finite_dyckConstrainedPath [.down, .up, .up] j).toFinset).filter
        fun γ ↦ γ.1.patternHeight [.down, .up, .up] = 0 ∧
          [.up, .up] <:+: γ.1.toList).card : R) := by
  classical
  have hr_uu : 1 ≤ patternAmplitude [.up, .up] := by rw [patternAmplitude_uu]; omega
  let S₀ := ((finite_dyckConstrainedPath [.down, .up, .up] j).toFinset).filter
    fun γ ↦ γ.1.patternHeight [.down, .up, .up] = 0
  have hpart := Finset.card_filter_add_card_filter_not (s := S₀)
    (fun γ ↦ [.up, .up] <:+: γ.1.toList)
  have h1 : S₀.filter (fun γ ↦ [.up, .up] <:+: γ.1.toList) =
      ((finite_dyckConstrainedPath [.down, .up, .up] j).toFinset).filter
        fun γ ↦ γ.1.patternHeight [.down, .up, .up] = 0 ∧ [.up, .up] <:+: γ.1.toList := by
    ext γ; simp only [S₀, Finset.mem_filter]; tauto
  have h2 : (S₀.filter (fun γ ↦ ¬ [.up, .up] <:+: γ.1.toList)).card =
      (((finite_dyckConstrainedPath [.up, .up] j).toFinset).filter
        fun δ ↦ δ.1.patternHeight [.up, .up] = 0).card := Finset.card_bij
    (fun γ hγ ↦ ⟨γ.1, γ.2.1, isPatternHeightConstrained_of_not_infix (Finset.mem_filter.mp hγ).2⟩)
    (fun γ hγ ↦ by
      simp only [S₀, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ ⊢
      exact ⟨hγ.1.1, SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hγ.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x : DyckConstrainedPath [.up, .up] ↦ x.1) heq))
    (fun δ hδ ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hδ
      have hδno := (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr_uu).mp hδ.2
      have hδduu : ¬ [.down, .up, .up] <:+: δ.1.toList :=
        fun h ↦ hδno (List.IsInfix.trans ⟨[.down], [], rfl⟩ h)
      refine ⟨⟨δ.1, δ.2.1, isPatternHeightConstrained_of_not_infix hδduu⟩, ?_, Subtype.ext rfl⟩
      simp only [S₀, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨⟨hδ.1, SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hδduu⟩, hδno⟩)
  rw [h1, h2] at hpart
  have hcast : (((((finite_dyckConstrainedPath [.down, .up, .up] j).toFinset).filter
      fun γ ↦ γ.1.patternHeight [.down, .up, .up] = 0 ∧ [.up, .up] <:+: γ.1.toList).card +
      (((finite_dyckConstrainedPath [.up, .up] j).toFinset).filter
        fun δ ↦ δ.1.patternHeight [.up, .up] = 0).card : ℕ) : R) = (S₀.card : R) :=
    congrArg Nat.cast hpart
  rw [Nat.cast_add, map_sub, coeff_dyckConstrainedFiberSeries,
    coeff_dyckConstrainedFiberSeries] at *
  exact sub_eq_of_eq_add hcast.symm

/-- Repaired functional equation $A_2(X) = X A_0(X) (A_0(X) - A_0^{(UU)}(X))$ for `DUU`. -/
theorem dyckConstrainedFiberSeries_duu_two_functional_eq (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.down, .up, .up] 2 =
      X * dyckConstrainedFiberSeries R [.down, .up, .up] 0 *
        (dyckConstrainedFiberSeries R [.down, .up, .up] 0 -
          dyckConstrainedFiberSeries R [.up, .up] 0) := by
  classical
  have hr1 : 1 ≤ patternAmplitude [.down, .up, .up] := by rw [patternAmplitude_duu]; omega
  exact dyck_archUD_series_of_iff [.down, .up, .up]
    (fun P ↦ P.patternHeight [.down, .up, .up] = 2)
    (fun α ↦ α.patternHeight [.down, .up, .up] = 0)
    (fun γ ↦ γ.patternHeight [.down, .up, .up] = 0 ∧ [.up, .up] <:+: γ.toList)
    (fun P hP ↦ (dyck_duu_height_two_iff hP).trans
      ⟨fun ⟨α, γ, ha, hg, hαno, hγno, hγuu, heq⟩ ↦ ⟨α, γ, ha, hg,
        isPatternHeightConstrained_of_not_infix hαno,
        SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hαno,
        isPatternHeightConstrained_of_not_infix hγno,
        ⟨SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hγno, hγuu⟩, heq⟩,
       fun ⟨α, γ, ha, hg, _, hα0, _, ⟨hγ0, hγuu⟩, heq⟩ ↦ ⟨α, γ, ha, hg,
        (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp hα0,
        (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp hγ0, hγuu, heq⟩⟩)
    (coeff_dyckConstrainedFiberSeries R [.down, .up, .up] 2)
    (coeff_dyckConstrainedFiberSeries R [.down, .up, .up] 0) (coeff_duu_zero_sub_uu_zero R)

/-- Cleared `(1 - X)` functional equation
`(1 - X) * A_2(X) = X * A_0(X) * ((1 - X) * A_0(X) - 1)` for `DUU`. -/
theorem one_sub_X_mul_dyckConstrainedFiberSeries_duu_two_functional_eq (R : Type*) [CommRing R] :
    (1 - X) * dyckConstrainedFiberSeries R [.down, .up, .up] 2 =
      X * dyckConstrainedFiberSeries R [.down, .up, .up] 0 *
        ((1 - X) * dyckConstrainedFiberSeries R [.down, .up, .up] 0 - 1) := by
  have h1 : (1 - X) * dyckConstrainedFiberSeries R [.down, .up, .up] 2 =
      X * dyckConstrainedFiberSeries R [.down, .up, .up] 0 *
        ((1 - X) * dyckConstrainedFiberSeries R [.down, .up, .up] 0 -
          (1 - X) * dyckConstrainedFiberSeries R [.up, .up] 0) := by
    linear_combination (1 - X) * dyckConstrainedFiberSeries_duu_two_functional_eq R
  rwa [one_sub_X_mul_dyckConstrainedFiberSeries_uu_zero R] at h1

/-- Cleared polynomial equation `(2 * X - 1) ^ 2 * A_2(X) = X ^ 3` for `DUU`. -/
theorem mul_dyckConstrainedFiberSeries_duu_two (R : Type*) [CommRing R] :
    (2 * X - 1) ^ 2 * dyckConstrainedFiberSeries R [.down, .up, .up] 2 = X ^ 3 := by
  have h1 : (1 - X) * ((2 * X - 1) ^ 2 * dyckConstrainedFiberSeries R [.down, .up, .up] 2) =
      X * ((2 * X - 1) * dyckConstrainedFiberSeries R [.down, .up, .up] 0) *
        ((1 - X) * ((2 * X - 1) * dyckConstrainedFiberSeries R [.down, .up, .up] 0) -
          (2 * X - 1)) := by
    linear_combination (2 * X - 1) ^ 2 *
      one_sub_X_mul_dyckConstrainedFiberSeries_duu_two_functional_eq R
  rw [mul_dyckConstrainedFiberSeries_duu_zero R] at h1
  exact (isUnit_one_sub_X R).mul_left_cancel (by linear_combination h1)

/-- Repaired rational closed form `A_2(X) = X ^ 3 * Ring.inverse ((2 * X - 1) ^ 2)` for `DUU`. -/
theorem dyckConstrainedFiberSeries_duu_two (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.down, .up, .up] 2 =
      X ^ 3 * Ring.inverse ((2 * X - 1) ^ 2) :=
  eq_mul_ringInverse (isUnit_duu_denom R) (mul_dyckConstrainedFiberSeries_duu_two R)

/-- Complete repaired `π = [.down, .up, .up]` ($DUU$) anchor package over any commutative ring
`R`. -/
theorem duu_dyckConstrainedFiberSeries_repaired_package (R : Type*) [CommRing R] :
    patternAmplitude [.down, .up, .up] = 2 ∧
      dyckConstrainedFiberSeries R [.down, .up, .up] 2 =
        X ^ 3 * Ring.inverse ((2 * X - 1) ^ 2) ∧
      dyckConstrainedFiberSeries R [.down, .up, .up] 1 = 0 ∧
      dyckConstrainedFiberSeries R [.down, .up, .up] 0 =
        (X - 1) * Ring.inverse (2 * X - 1) :=
  ⟨patternAmplitude_duu, dyckConstrainedFiberSeries_duu_two R,
    dyckConstrainedFiberSeries_duu_one R, dyckConstrainedFiberSeries_duu_zero R⟩

/-- Path-level counterexample for `π = DUU`: the semilength-`4` Dyck path
$P = UD \cdot UUDD \cdot UD = \mathrm{archUD}(0, \mathrm{archUD}(\mathrm{archUD}(0, 0),
\mathrm{archUD}(0, 0)))$ belongs to $\mathcal{D}^{h_{DUU}, \ge}$ with $h_{DUU}(P) = 2$, yet cannot
be written in the form $U \alpha D U \beta D$. -/
theorem duu_suffix_counterexample :
    let P := SkewMotzkinPath.archUD 0
      (SkewMotzkinPath.archUD (SkewMotzkinPath.archUD 0 0) (SkewMotzkinPath.archUD 0 0))
    P.IsDyck ∧ P.semilength = 4 ∧
      IsPatternHeightConstrained [.down, .up, .up] P ∧
      P.patternHeight [.down, .up, .up] = 2 ∧
      ¬ ∃ α β, α.IsDyck ∧ β.IsDyck ∧
        ¬ [.down, .up, .up] <:+: α.toList ∧ ¬ [.down, .up, .up] <:+: β.toList ∧
        P = SkewMotzkinPath.archUD α (SkewMotzkinPath.archUD β 0) := by
  dsimp only
  refine ⟨by simp, by simp, by simp only [isPatternHeightConstrained_archUD,
    isPatternHeightConstrained_zero, and_true, true_and]; decide, by decide, ?_⟩
  rintro ⟨α, β, _, _, _, _, heq⟩
  rcases archUD_eq_archUD_iff.mp heq with ⟨_, h2⟩
  rcases archUD_eq_archUD_iff.mp h2 with ⟨_, h4⟩
  exact SkewMotzkinPath.archUD_ne_zero 0 0 h4

private lemma coeff_four_of_duu_denom_mul {S R₀ : ℤ⟦X⟧}
    (h : (2 * (X : ℤ⟦X⟧) - 1) ^ 2 * S = R₀) :
    coeff 4 S = coeff 4 R₀ + 4 * coeff 3 R₀ + 12 * coeff 2 R₀ +
      32 * coeff 1 R₀ + 80 * coeff 0 R₀ := by
  have hexp : ∀ n, coeff n ((2 * (X : ℤ⟦X⟧) - 1) ^ 2 * S) =
      coeff n S - 4 * (if 1 ≤ n then coeff (n - 1) S else 0) +
        4 * (if 2 ≤ n then coeff (n - 2) S else 0) := fun n ↦ by
    rw [show (2 * (X : ℤ⟦X⟧) - 1) ^ 2 * S = S - C 4 * (X ^ 1 * S) + C 4 * (X ^ 2 * S) by
      rw [pow_one, map_ofNat]; ring]
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  have hc := fun k ↦ by have hk := congrArg (coeff k) h; rwa [hexp k] at hk
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3; have hc4 := hc 4
  simp only [Nat.not_le_of_gt (by decide : 0 < 1), Nat.not_le_of_gt (by decide : 0 < 2),
    Nat.not_le_of_gt (by decide : 1 < 2), le_refl, Nat.one_le_of_lt (by decide : 1 < 2),
    Nat.le_of_lt (by decide : 1 < 3), Nat.le_of_lt (by decide : 2 < 3),
    Nat.le_of_lt (by decide : 1 < 4), Nat.le_of_lt (by decide : 2 < 4), ↓reduceIte,
    coeff_zero_eq_constantCoeff] at hc0 hc1 hc2 hc3 hc4 ⊢
  norm_num at hc0 hc1 hc2 hc3 hc4
  linarith

/-- Series-level counterexample for `π = DUU`: `(2 * X - 1) ^ 2 * A_2(X) ≠ X ^ 3 * (1 - X)`
over `ℤ`, with true semilength-`4` count `4` versus the claimed `3`. -/
theorem dyckConstrainedFiberSeries_duu_two_ne_paper_claim :
    (2 * (X : ℤ⟦X⟧) - 1) ^ 2 * dyckConstrainedFiberSeries ℤ [.down, .up, .up] 2 ≠
      X ^ 3 * (1 - X) ∧
    coeff 4 (dyckConstrainedFiberSeries ℤ [.down, .up, .up] 2) = 4 ∧
    coeff 4 ((X : ℤ⟦X⟧) ^ 3 * (1 - X) * Ring.inverse ((2 * X - 1) ^ 2)) = 3 := by
  have hUeq := mul_dyckConstrainedFiberSeries_duu_two ℤ
  have hWeq : (2 * (X : ℤ⟦X⟧) - 1) ^ 2 *
      ((X : ℤ⟦X⟧) ^ 3 * (1 - X) * Ring.inverse ((2 * X - 1) ^ 2)) = X ^ 3 - X ^ 4 := by
    rw [show (2 * (X : ℤ⟦X⟧) - 1) ^ 2 * ((X : ℤ⟦X⟧) ^ 3 * (1 - X) *
      Ring.inverse ((2 * X - 1) ^ 2)) = (X ^ 3 * (1 - X)) * ((2 * X - 1) ^ 2 *
      Ring.inverse ((2 * X - 1) ^ 2)) by ring, Ring.mul_inverse_cancel _ (isUnit_duu_denom ℤ)]
    ring
  refine ⟨fun hne ↦ ?_, by simpa using coeff_four_of_duu_denom_mul hUeq,
    by simpa using coeff_four_of_duu_denom_mul hWeq⟩
  have hc4 := congrArg (coeff 4) (hUeq.symm.trans hne)
  rw [show (X : ℤ⟦X⟧) ^ 3 * (1 - X) = X ^ 3 - X ^ 4 by ring] at hc4; simp at hc4

end Papers.arxiv_2110_02831
