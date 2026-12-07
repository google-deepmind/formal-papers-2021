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

public import Papers.arxiv_2110_02831.ConstrainedTableDP

/-!
# Verification of All Rows of Tables 1–4 and Path-Height Equivalence

Algebraic generating-series equivalences and verified boundary-height DP checks confirming every
entry of Tables 1–4 in Section 3 of Jean-Luc Baril and Sergey Kirgizov, *Lattice paths with a
first return decomposition constrained by the maximal height of a pattern* (`arXiv:2110.02831v2`),
under standard Lean axioms.

## Source correspondence (`arXiv:2110.02831v2`)

- Section 3 (`h = h_U`, L303–305): `dyckWordPathHeightSeries_eq`, `dyckPathHeightSeries_eq`,
  `motzkinPathHeightSeries_eq`, `skewDyckPathHeightSeries_eq`, `skewMotzkinPathHeightSeries_eq`.
- Section 3.1, Table 1 (Dyck paths, `1 ≤ n ≤ 8` / `1 ≤ n ≤ 9`, L449–458):
  `dyckConstrainedSeries_ud_eq_motzkinSeries`, `table1_dyck_motzkin_values`,
  `table1_dyck_h_values`, `table1_dyck_du_values`, `table1_dyck_uuu_ddd_values`,
  `table1_dyck_udu_dud_values`, `table1_dyck_duu_values`, `table1_dyck_all_rows`.
- Section 3.1, Table 2 (Motzkin paths, `1 ≤ n ≤ 9`, L470–481): `table2_motzkin_up_values`,
  `table2_motzkin_h_values`, `table2_motzkin_flat_values`, `table2_motzkin_uu_dd_values`,
  `table2_motzkin_ud_values`, `table2_motzkin_du_values`, `table2_motzkin_uf_fd_values`,
  `table2_motzkin_df_fu_values`, `table2_motzkin_ff_values`, `table2_motzkin_all_rows`.
- Section 3.2, Table 3 (Skew Dyck paths, `1 ≤ n ≤ 9`, L584–594): `table3_skewDyck_up_values`,
  `table3_skewDyck_h_values`, `table3_skewDyck_group1_values`, `table3_skewDyck_l_dl_values`,
  `table3_skewDyck_dd_values`, `table3_skewDyck_du_values`, `table3_skewDyck_ld_values`,
  `table3_skewDyck_ll_values`, `table3_skewDyck_all_rows`.
- Section 3.2, Table 4 (Skew Motzkin paths, `1 ≤ n ≤ 11`, L609–616): `table4_skewMotzkin_up_values`,
  `table4_skewMotzkin_h_values`, `table4_skewMotzkin_down_values`,
  `table4_skewMotzkin_flat_values`, `table4_skewMotzkin_left_values`, `table4_skewMotzkin_all_rows`.

## Formalization Notes

- Table 4 header (L610) prints `$a_n, 1 \le n \le 9$` above 11-term rows (`1 ≤ n ≤ 11`); all 11
  terms of each row are verified in `table4_skewMotzkin_all_rows`.
- Table 1 row 1 (L452) omits the `n = 9` Motzkin value (`Nat.motzkin 9 = 835`) while rows 2–5
  give 9 terms (`1 ≤ n ≤ 9`).
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### Private local helpers -/

private lemma isUnit_one_sub_X (R : Type*) [CommRing R] : IsUnit (1 - (X : R⟦X⟧)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

private def flatPow : ℕ → SkewMotzkinPath
  | 0 => 0
  | n + 1 => SkewMotzkinPath.flatCons (flatPow n)

private def nestPow : ℕ → SkewMotzkinPath
  | 0 => 0
  | n + 1 => SkewMotzkinPath.archUD (nestPow n) 0

private lemma isMotzkin_flatPow : ∀ n, (flatPow n).IsMotzkin
  | 0 => SkewMotzkinPath.isMotzkin_zero
  | n + 1 => (SkewMotzkinPath.isMotzkin_flatCons _).mpr (isMotzkin_flatPow n)

private lemma isDyck_nestPow : ∀ n, (nestPow n).IsDyck
  | 0 => SkewMotzkinPath.isDyck_zero
  | n + 1 => (SkewMotzkinPath.isDyck_archUD _ 0).mpr ⟨isDyck_nestPow n, SkewMotzkinPath.isDyck_zero⟩

@[simp] private lemma length_flatPow (n : ℕ) : (flatPow n).length = n := by
  induction n <;> simp [flatPow, *]

@[simp] private lemma semilength_nestPow (n : ℕ) : (nestPow n).semilength = n := by
  induction n <;> simp [nestPow, *]

private lemma card_filter_three {α : Type*} (S : Finset α) (p₁ p₂ p₃ : α → Prop)
    [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    (hcov : ∀ x ∈ S, p₁ x ∨ p₂ x ∨ p₃ x) (h12 : ∀ x ∈ S, p₁ x → ¬ p₂ x)
    (h13 : ∀ x ∈ S, p₁ x → ¬ p₃ x) (h23 : ∀ x ∈ S, p₂ x → ¬ p₃ x) :
    S.card = (S.filter p₁).card + (S.filter p₂).card + (S.filter p₃).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := S) p₁
  have h2 := Finset.card_filter_add_card_filter_not (s := S.filter fun x ↦ ¬ p₁ x) p₂
  have e2 : (S.filter fun x ↦ ¬ p₁ x).filter p₂ = S.filter p₂ := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun h1 ↦ h12 x h.1 h1 h.2⟩, h.2⟩⟩
  have e3 : (S.filter fun x ↦ ¬ p₁ x).filter (fun x ↦ ¬ p₂ x) = S.filter p₃ := by
    ext x; simp only [Finset.mem_filter]
    refine ⟨fun ⟨⟨hx, hn1⟩, hn2⟩ ↦ ⟨hx, ?_⟩,
      fun ⟨hx, h3⟩ ↦ ⟨⟨hx, fun h1 ↦ h13 x hx h1 h3⟩, fun h2 ↦ h23 x hx h2 h3⟩⟩
    rcases hcov x hx with h1 | h2 | h3; exacts [absurd h1 hn1, absurd h2 hn2, h3]
  rw [e2, e3] at h2; omega

/-! ### Path-height ($h$) classes and generating-series equivalence with $h_U$ -/

/-- Finiteness of size-`n` fibers for `DyckWord` satisfying `IsDyckWordPathHeightConstrained`. -/
theorem finite_dyckWordPathHeightConstrained (n : ℕ) :
    {w : {w : DyckWord // IsDyckWordPathHeightConstrained w} | w.1.semilength = n}.Finite := by
  refine ((finite_dyckConstrainedPath [.up] n).image (fun P ↦ dyckConstrainedUpEquiv P)).subset ?_
  intro w hw
  refine ⟨dyckConstrainedUpEquiv.symm w, ?_, dyckConstrainedUpEquiv.apply_symm_apply w⟩
  simpa using hw

/-- Finiteness of semilength-`n` Dyck paths satisfying `IsPathHeightConstrained`. -/
theorem finite_dyckPathHeightConstrained (n : ℕ) :
    {P : {P : SkewMotzkinPath // P.IsDyck ∧ IsPathHeightConstrained P} |
      P.1.semilength = n}.Finite := by
  refine ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).preimage
    Subtype.val_injective.injOn).subset fun P hP ↦ ⟨P.2.1.isSkewDyck, hP⟩

/-- Finiteness of length-`n` Motzkin paths satisfying `IsPathHeightConstrained`. -/
theorem finite_motzkinPathHeightConstrained (n : ℕ) :
    {P : {P : SkewMotzkinPath // P.IsMotzkin ∧ IsPathHeightConstrained P} |
      P.1.length = n}.Finite :=
  (SkewMotzkinPath.finite_length_eq n).preimage Subtype.val_injective.injOn

/-- Finiteness of semilength-`n` skew Dyck paths satisfying `IsPathHeightConstrained`. -/
theorem finite_skewDyckPathHeightConstrained (n : ℕ) :
    {P : {P : SkewMotzkinPath // P.IsSkewDyck ∧ IsPathHeightConstrained P} |
      P.1.semilength = n}.Finite := by
  refine ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).preimage
    Subtype.val_injective.injOn).subset fun P hP ↦ ⟨P.2.1, hP⟩

/-- Finiteness of length-`n` skew Motzkin paths satisfying `IsPathHeightConstrained`. -/
theorem finite_skewMotzkinPathHeightConstrained (n : ℕ) :
    {P : {P : SkewMotzkinPath // IsPathHeightConstrained P} | P.1.length = n}.Finite :=
  (SkewMotzkinPath.finite_length_eq n).preimage Subtype.val_injective.injOn

/-- Generating series of path-height constrained `DyckWord`s ($\mathcal{D}^{h,\ge}$). -/
noncomputable def dyckWordPathHeightSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  classSeries R (fun w : {w : DyckWord // IsDyckWordPathHeightConstrained w} ↦ w.1.semilength)
    finite_dyckWordPathHeightConstrained

/-- Generating series of path-height constrained Dyck paths (`IsPathHeightConstrained`). -/
noncomputable def dyckPathHeightSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  classSeries R
    (fun P : {P : SkewMotzkinPath // P.IsDyck ∧ IsPathHeightConstrained P} ↦ P.1.semilength)
    finite_dyckPathHeightConstrained

/-- Generating series of path-height constrained Motzkin paths (`IsPathHeightConstrained`). -/
noncomputable def motzkinPathHeightSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  classSeries R
    (fun P : {P : SkewMotzkinPath // P.IsMotzkin ∧ IsPathHeightConstrained P} ↦ P.1.length)
    finite_motzkinPathHeightConstrained

/-- Generating series of path-height constrained skew Dyck paths (`IsPathHeightConstrained`). -/
noncomputable def skewDyckPathHeightSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  classSeries R
    (fun P : {P : SkewMotzkinPath // P.IsSkewDyck ∧ IsPathHeightConstrained P} ↦ P.1.semilength)
    finite_skewDyckPathHeightConstrained

/-- Generating series of path-height constrained skew Motzkin paths (`IsPathHeightConstrained`). -/
noncomputable def skewMotzkinPathHeightSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  classSeries R (fun P : {P : SkewMotzkinPath // IsPathHeightConstrained P} ↦ P.1.length)
    finite_skewMotzkinPathHeightConstrained

/-- `dyckWordPathHeightSeries R` equals `dyckConstrainedSeries R [.up]`. -/
theorem dyckWordPathHeightSeries_eq (R : Type*) [Semiring R] :
    dyckWordPathHeightSeries R = dyckConstrainedSeries R [.up] := by
  ext n; rw [dyckWordPathHeightSeries, coeff_classSeries, coeff_dyckConstrainedSeries]
  congr 1; symm
  exact Finset.card_bij (fun P _ ↦ dyckConstrainedUpEquiv P)
    (fun P hP ↦ by simpa using hP) (fun _ _ _ _ h ↦ dyckConstrainedUpEquiv.injective h)
    (fun w hw ↦ ⟨dyckConstrainedUpEquiv.symm w, by simpa using hw,
      dyckConstrainedUpEquiv.apply_symm_apply w⟩)

private lemma pathHeight_classSeries_eq_constrained (Q : SkewMotzkinPath → Prop)
    (size : SkewMotzkinPath → ℕ)
    (hfin₁ : ∀ n, {P : {P : SkewMotzkinPath // Q P ∧ IsPathHeightConstrained P} |
      size P.1 = n}.Finite)
    (hfin₂ : ∀ n, {P : {P : SkewMotzkinPath // Q P ∧ IsPatternHeightConstrained [.up] P} |
      size P.1 = n}.Finite)
    (R : Type*) [Semiring R] :
    classSeries R (fun P : {P : SkewMotzkinPath // Q P ∧ IsPathHeightConstrained P} ↦ size P.1)
        hfin₁ =
      classSeries R
        (fun P : {P : SkewMotzkinPath // Q P ∧ IsPatternHeightConstrained [.up] P} ↦ size P.1)
        hfin₂ := by
  ext n; rw [coeff_classSeries, coeff_classSeries]; congr 1
  exact Finset.card_bij
    (fun P _ ↦ ⟨P.1, P.2.1, (isPathHeightConstrained_iff_up P.1).mp P.2.2⟩)
    (fun _ hP ↦ by simpa using hP)
    (fun _ _ _ _ h ↦ Subtype.ext (by simp only [Subtype.mk.injEq] at h; exact h))
    (fun P' hP' ↦ ⟨⟨P'.1, P'.2.1, (isPathHeightConstrained_iff_up P'.1).mpr P'.2.2⟩,
      by simpa using hP', Subtype.ext rfl⟩)

/-- `dyckPathHeightSeries R` equals `dyckConstrainedSeries R [.up]` ($h = h_U$). -/
theorem dyckPathHeightSeries_eq (R : Type*) [Semiring R] :
    dyckPathHeightSeries R = dyckConstrainedSeries R [.up] :=
  pathHeight_classSeries_eq_constrained SkewMotzkinPath.IsDyck SkewMotzkinPath.semilength
    finite_dyckPathHeightConstrained (finite_dyckConstrainedPath [.up]) R

/-- `motzkinPathHeightSeries R` equals `motzkinConstrainedSeries R [.up]` ($h = h_U$). -/
theorem motzkinPathHeightSeries_eq (R : Type*) [Semiring R] :
    motzkinPathHeightSeries R = motzkinConstrainedSeries R [.up] :=
  pathHeight_classSeries_eq_constrained SkewMotzkinPath.IsMotzkin SkewMotzkinPath.length
    finite_motzkinPathHeightConstrained (finite_motzkinConstrainedPath [.up]) R

/-- `skewDyckPathHeightSeries R` equals `skewDyckConstrainedSeries R [.up]` ($h = h_U$). -/
theorem skewDyckPathHeightSeries_eq (R : Type*) [Semiring R] :
    skewDyckPathHeightSeries R = skewDyckConstrainedSeries R [.up] :=
  pathHeight_classSeries_eq_constrained SkewMotzkinPath.IsSkewDyck SkewMotzkinPath.semilength
    finite_skewDyckPathHeightConstrained (finite_skewDyckConstrainedPath [.up]) R

/-- `skewMotzkinPathHeightSeries R` equals `skewMotzkinConstrainedSeries R [.up]` ($h = h_U$). -/
theorem skewMotzkinPathHeightSeries_eq (R : Type*) [Semiring R] :
    skewMotzkinPathHeightSeries R = skewMotzkinConstrainedSeries R [.up] := by
  ext n; rw [skewMotzkinPathHeightSeries, coeff_classSeries, coeff_skewMotzkinConstrainedSeries]
  congr 1
  exact Finset.card_bij
    (fun P _ ↦ ⟨P.1, (isPathHeightConstrained_iff_up P.1).mp P.2⟩)
    (fun _ hP ↦ by simpa using hP)
    (fun _ _ _ _ h ↦ Subtype.ext (by simp only [Subtype.mk.injEq] at h; exact h))
    (fun Q hQ ↦ ⟨⟨Q.1, (isPathHeightConstrained_iff_up Q.1).mpr Q.2⟩,
      by simpa using hQ, Subtype.ext rfl⟩)

/-! ### `UD` Motzkin equivalence and Table 1 (Dyck paths) -/

/-- Vertical amplitude of `π = [.up, .down]` ($UD$) equals `1`. -/
@[simp, grind =]
theorem patternAmplitude_ud : patternAmplitude [.up, .down] = 1 := by decide

private lemma ud_infix_of_isDyck_ne_zero : ∀ {P : SkewMotzkinPath}, P.IsDyck → P ≠ 0 →
    [.up, .down] <:+: P.toList :=
  fun {P} ↦ SkewMotzkinPath.firstReturnInduction
    (motive := fun P ↦ P.IsDyck → P ≠ 0 → [.up, .down] <:+: P.toList)
    (fun _ h ↦ absurd rfl h)
    (fun γ _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_flatCons_iff γ).mp h) id)
    (fun α β ih _ hd _ ↦ by
      by_cases hα : α = 0
      · subst hα; exact ⟨[], β.toList, by simp⟩
      · exact (ih ((SkewMotzkinPath.isDyck_archUD α β).mp hd).1 hα).trans
          ⟨[.up], .down :: β.toList, by simp⟩)
    (fun α hne _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_archUL_iff α hne).mp h) id)
    (fun α hne γ _ _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_archULF_iff α hne γ).mp h) id) P

private lemma dyckConstrainedFiberSeries_ud_zero (R : Type*) [Semiring R] :
    dyckConstrainedFiberSeries R [.up, .down] 0 = 1 :=
  fiberSeries_zero_eq_one (fun n ↦ (finite_dyckConstrainedPath [.up, .down] n).toFinset)
    (fun Q ↦ Q.1.semilength) [.up, .down] (fun _ _ ↦ by simp)
    (coeff_dyckConstrainedFiberSeries R [.up, .down] 0)
    ⟨SkewMotzkinPath.isDyck_zero, isPatternHeightConstrained_zero [.up, .down]⟩ rfl
    (fun Q hs ↦ (SkewMotzkinPath.length_eq_zero_iff Q.1).mp
      (by rw [← Q.2.1.isSkewDyck.two_mul_semilength_eq_length, hs]))
    (fun _ Q hs h0 ↦ absurd (ud_infix_of_isDyck_ne_zero Q.2.1 (fun hQ0 ↦ by
      rw [hQ0, SkewMotzkinPath.semilength_zero] at hs; omega))
      ((SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix (by rw [patternAmplitude_ud])).mp h0))

private lemma dyckConstrainedFiberSeries_ud_one_functional_eq (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.up, .down] 1 =
      X * 1 * (dyckConstrainedFiberSeries R [.up, .down] 0 +
        dyckConstrainedFiberSeries R [.up, .down] 1) := by
  classical
  have hr1 : 1 ≤ patternAmplitude [.up, .down] := by rw [patternAmplitude_ud]
  have h00 : (SkewMotzkinPath.archUD 0 0).patternHeight [.up, .down] = 1 := by decide
  rw [show dyckConstrainedFiberSeries R [.up, .down] 0 +
      dyckConstrainedFiberSeries R [.up, .down] 1 =
      partialSeriesSum (dyckConstrainedFiberSeries R [.up, .down]) 1 by
    rw [partialSeriesSum_succ, partialSeriesSum_zero]]
  refine dyck_archUD_series_of_iff [.up, .down] (fun P ↦ P.patternHeight [.up, .down] = 1)
    (fun α ↦ α = 0) (fun β ↦ β.patternHeight [.up, .down] ≤ 1) (fun P hP ↦ ?_)
    (coeff_dyckConstrainedFiberSeries R [.up, .down] 1) (fun i ↦ ?_)
    (coeff_dyckPartialSeriesSum [.up, .down] 1)
  · rcases (SkewMotzkinPath.isDyck_iff_firstReturn P).mp hP with rfl | ⟨α, β, hαd, hβd, rfl⟩
    · rw [SkewMotzkinPath.patternHeight_zero]
      exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦
        absurd (congrArg SkewMotzkinPath.firstReturnEquiv h) (by simp)⟩
    · constructor
      · rintro ⟨hcon, hh⟩
        rcases (isPatternHeightConstrained_archUD [.up, .down] α β).mp hcon with ⟨hβle, _, hβc⟩
        obtain rfl : α = 0 := by_contra fun hne ↦ by
          have := SkewMotzkinPath.patternAmplitude_add_one_le_patternHeight_archUD_zero
            (ud_infix_of_isDyck_ne_zero hαd hne)
          have := archUD_part_le α β [.up, .down]; rw [patternAmplitude_ud] at *; omega
        exact ⟨0, β, SkewMotzkinPath.isDyck_zero, hβd, isPatternHeightConstrained_zero _, rfl,
          hβc, h00 ▸ hβle, rfl⟩
      · rintro ⟨α', β', _, _, _, rfl, hβc, hβle, heq⟩
        rcases archUD_eq_archUD_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨(isPatternHeightConstrained_archUD [.up, .down] 0 β).mpr
          ⟨h00 ▸ hβle, isPatternHeightConstrained_zero _, hβc⟩,
          (patternHeight_archUD_eq_amp (h00.trans patternAmplitude_ud.symm)
            (hβle.trans_eq patternAmplitude_ud.symm)).trans patternAmplitude_ud⟩
  · rw [coeff_one]; cases i with
    | zero =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        card_dyck_filter_eq_one [.up, .down] 0 (fun α ↦ α.1 = 0)
          ⟨0, SkewMotzkinPath.isDyck_zero, isPatternHeightConstrained_zero _⟩ rfl rfl
          (fun _ _ h ↦ h), Nat.cast_one]
    | succ m =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
        (Finset.filter_eq_empty_iff (p := fun Q : DyckConstrainedPath [.up, .down] ↦ Q.1 = 0)).mpr
          (fun Q hQ h0 ↦ by simp [h0] at hQ), Finset.card_empty, Nat.cast_zero]

/-- Over any commutative ring `R`, `dyckConstrainedSeries R [.up, .down]` equals
`motzkinSeries R` (OEIS A001006). -/
@[simp]
theorem dyckConstrainedSeries_ud_eq_motzkinSeries (R : Type*) [CommRing R] :
    dyckConstrainedSeries R [.up, .down] = motzkinSeries R := by
  have hr1 : 1 ≤ patternAmplitude [.up, .down] := by rw [patternAmplitude_ud]
  have h1_ud : (1 - X) * dyckConstrainedFiberSeries R [.up, .down] 1 = X := by
    have hfe := dyckConstrainedFiberSeries_ud_one_functional_eq R
    rw [dyckConstrainedFiberSeries_ud_zero R] at hfe; linear_combination hfe
  have h1_up : (1 - X) * dyckConstrainedFiberSeries R [.up] 1 = X := by
    have hrec := isAnchoredMobiusRecurrence_zero_dyckConstrainedFiberSeries_up R 1 le_rfl
    rw [zero_add, partialSeriesSum_succ, partialSeriesSum_zero,
      dyckConstrainedFiberSeries_up_zero R] at hrec; linear_combination hrec
  refine (dyckConstrainedSeries_congr ?_).trans (dyckConstrainedSeries_up_eq_motzkinSeries R)
  refine eq_of_isAnchoredMobiusRecurrence constantCoeff_X
    (patternAmplitude_ud ▸
      isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le R (π := [.up, .down]) hr1)
    (patternAmplitude_up ▸
      isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le R (π := [.up])
        (by rw [patternAmplitude_up])) fun i hi ↦ ?_
  rcases i with _ | _ | _
  · rw [dyckConstrainedFiberSeries_ud_zero R, dyckConstrainedFiberSeries_up_zero R]
  · exact (isUnit_one_sub_X R).mul_left_cancel (h1_ud.trans h1_up.symm)
  · omega

/-- Table 1 row 1 (`1 ≤ n ≤ 8`) for `U, D, UD, UU, DD, UDD, UUD`:
`[1, 2, 4, 9, 21, 51, 127, 323]` (OEIS `A001006`). -/
theorem table1_dyck_motzkin_values :
    ∀ π ∈ ([[.up], [.down], [.up, .down], [.up, .up], [.down, .down],
      [.up, .down, .down], [.up, .up, .down]] : List (List SkewMotzkinStep)),
      (List.range 8).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
        [1, 2, 4, 9, 21, 51, 127, 323] := by
  have hmot := motzkinSeries_table1_values
  intro π hπ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [dyckConstrainedSeries_up_eq_motzkinSeries]; exact hmot
  · rw [show ([.down] : List SkewMotzkinStep) = reverseComplementWord [.up] by decide,
      dyckConstrainedSeries_reverseComplementWord, dyckConstrainedSeries_up_eq_motzkinSeries]
    exact hmot
  · rw [dyckConstrainedSeries_ud_eq_motzkinSeries]; exact hmot
  · rw [dyckConstrainedSeries_uu_eq_motzkinSeries]; exact hmot
  · rw [show ([.down, .down] : List SkewMotzkinStep) = reverseComplementWord [.up, .up] by decide,
      dyckConstrainedSeries_reverseComplementWord, dyckConstrainedSeries_uu_eq_motzkinSeries]
    exact hmot
  · rw [show ([.up, .down, .down] : List SkewMotzkinStep) =
        reverseComplementWord [.up, .up, .down] by decide,
      dyckConstrainedSeries_reverseComplementWord, dyckConstrainedSeries_uud_eq_motzkinSeries]
    exact hmot
  · rw [dyckConstrainedSeries_uud_eq_motzkinSeries]; exact hmot

/-- Table 1 row 1 (`1 ≤ n ≤ 8`) for path height `h` (`IsPathHeightConstrained` and
`IsDyckWordPathHeightConstrained`): `[1, 2, 4, 9, 21, 51, 127, 323]`. -/
theorem table1_dyck_h_values :
    (List.range 8).map (fun i ↦ coeff (i + 1) (dyckPathHeightSeries ℤ)) =
        [1, 2, 4, 9, 21, 51, 127, 323] ∧
      (List.range 8).map (fun i ↦ coeff (i + 1) (dyckWordPathHeightSeries ℤ)) =
        [1, 2, 4, 9, 21, 51, 127, 323] := by
  rw [dyckPathHeightSeries_eq, dyckWordPathHeightSeries_eq,
    dyckConstrainedSeries_up_eq_motzkinSeries]
  exact ⟨motzkinSeries_table1_values, motzkinSeries_table1_values⟩

private lemma patternAmplitude_du : patternAmplitude [.down, .up] = 1 := by decide

private lemma du_infix_archUD_iff {α β : SkewMotzkinPath} (hβ : β.IsDyck) :
    [.down, .up] <:+: (SkewMotzkinPath.archUD α β).toList ↔ [.down, .up] <:+: α.toList ∨ β ≠ 0 := by
  rw [down_up_cons_infix_archUD_iff [] (by simp) α β]
  exact ⟨fun h ↦ h.elim Or.inl (·.elim (fun ⟨v, hv⟩ ↦ Or.inr fun h0 ↦ by simp [h0] at hv)
    fun ⟨u, v, heq⟩ ↦ Or.inr fun h0 ↦ by simp [h0] at heq),
    fun h ↦ h.elim Or.inl fun hne ↦ let ⟨w, hw⟩ := dyck_toList_cons_up hβ hne
      Or.inr (Or.inl ⟨w, by simpa using hw⟩)⟩

private lemma not_du_nestPow : ∀ n : ℕ, ¬ [.down, .up] <:+: (nestPow n).toList
  | 0 => by decide
  | n + 1 => by
    change ¬ [.down, .up] <:+: (SkewMotzkinPath.archUD (nestPow n) 0).toList
    rw [du_infix_archUD_iff SkewMotzkinPath.isDyck_zero]; simp [not_du_nestPow n]

private lemma eq_nestPow_of_dyck_not_du : ∀ (n : ℕ) {P : SkewMotzkinPath}, P.IsDyck →
    P.semilength = n → ¬ [.down, .up] <:+: P.toList → P = nestPow n
  | 0, P, hP, hs, _ => (SkewMotzkinPath.length_eq_zero_iff P).mp
      (by rw [← hP.isSkewDyck.two_mul_semilength_eq_length, hs])
  | n + 1, P, hP, hs, hno => by
    rcases (SkewMotzkinPath.isDyck_iff_firstReturn P).mp hP with rfl | ⟨α, β, hαd, hβd, rfl⟩
    · simp at hs
    · rw [du_infix_archUD_iff hβd] at hno
      obtain rfl : β = 0 := by_contra fun hne ↦ hno (Or.inr hne)
      simp only [SkewMotzkinPath.semilength_archUD, SkewMotzkinPath.semilength_zero, add_zero] at hs
      rw [eq_nestPow_of_dyck_not_du n hαd (Nat.succ.inj hs) (fun h ↦ hno (Or.inl h))]; rfl

private lemma dyck_du_height_one_iff {P : SkewMotzkinPath} (hP : P.IsDyck) :
    IsPatternHeightConstrained [.down, .up] P ∧ P.patternHeight [.down, .up] = 1 ↔
      ∃ α β, α.IsDyck ∧ β.IsDyck ∧ ¬ [.down, .up] <:+: α.toList ∧
        ¬ [.down, .up] <:+: β.toList ∧ β ≠ 0 ∧ P = SkewMotzkinPath.archUD α β := by
  rw [← patternAmplitude_du, dyck_height_eq_amp_of_archUD_zero (by rw [patternAmplitude_du])
    (fun α h ↦ by rw [du_infix_archUD_iff SkewMotzkinPath.isDyck_zero]; simp [h]) hP]
  refine exists₂_congr fun α β ↦ and_congr_right fun _ ↦ and_congr_right fun hβd ↦
    and_congr_right fun hαno ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [du_infix_archUD_iff hβd]; exact ⟨fun h ↦ h.elim (absurd · hαno) id, Or.inr⟩

/-- Table 1 row 2 (`1 ≤ n ≤ 9`) for `DU`: `[1, 2, 4, 8, 17, 39, 94, 233, 588]`. -/
theorem table1_dyck_du_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ [.down, .up])) =
      [1, 2, 4, 8, 17, 39, 94, 233, 588] := by
  classical
  have hr1 : 1 ≤ patternAmplitude [.down, .up] := by rw [patternAmplitude_du]
  have h0 : (1 - (X : ℤ⟦X⟧)) * dyckConstrainedFiberSeries ℤ [.down, .up] 0 = 1 :=
    one_sub_X_mul_fiber_zero_of_unique
      (fun m ↦ (finite_dyckConstrainedPath [.down, .up] m).toFinset) (fun Q ↦ Q.1.semilength)
      [.down, .up] hr1 nestPow
      (fun m ↦ ⟨isDyck_nestPow m, isPatternHeightConstrained_of_not_infix (not_du_nestPow m)⟩)
      semilength_nestPow (fun _ _ ↦ by simp) not_du_nestPow
      (fun _ Q hs hno ↦ eq_nestPow_of_dyck_not_du _ Q.2.1 hs hno)
      (coeff_dyckConstrainedFiberSeries ℤ [.down, .up] 0)
  have hfe : dyckConstrainedFiberSeries ℤ [.down, .up] 1 =
      X * dyckConstrainedFiberSeries ℤ [.down, .up] 0 *
        (dyckConstrainedFiberSeries ℤ [.down, .up] 0 - 1) :=
    dyck_archUD_series_of_iff [.down, .up] (fun P ↦ P.patternHeight [.down, .up] = 1)
      (fun α ↦ α.patternHeight [.down, .up] = 0)
      (fun β ↦ β.patternHeight [.down, .up] = 0 ∧ β ≠ 0)
      (fun P hP ↦ (dyck_du_height_one_iff hP).trans
        ⟨fun ⟨α, β, ha, hb, hαno, hβno, hβne, heq⟩ ↦ ⟨α, β, ha, hb,
          isPatternHeightConstrained_of_not_infix hαno,
          SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hαno,
          isPatternHeightConstrained_of_not_infix hβno,
          ⟨SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hβno, hβne⟩, heq⟩,
         fun ⟨α, β, ha, hb, _, hα0, _, ⟨hβ0, hβne⟩, heq⟩ ↦ ⟨α, β, ha, hb,
          (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp hα0,
          (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp hβ0, hβne, heq⟩⟩)
      (coeff_dyckConstrainedFiberSeries ℤ [.down, .up] 1)
      (coeff_dyckConstrainedFiberSeries ℤ [.down, .up] 0) (coeff_dyckFiberZero_sub_one [.down, .up])
  have hu : (1 - (X : ℤ⟦X⟧)) ^ 2 * dyckConstrainedFiberSeries ℤ [.down, .up] 1 = X ^ 2 := by
    have h1 : (1 - (X : ℤ⟦X⟧)) ^ 2 * dyckConstrainedFiberSeries ℤ [.down, .up] 1 =
        X * ((1 - X) * dyckConstrainedFiberSeries ℤ [.down, .up] 0) *
          ((1 - X) * dyckConstrainedFiberSeries ℤ [.down, .up] 0 - (1 - X)) := by
      linear_combination (1 - (X : ℤ⟦X⟧)) ^ 2 * hfe
    rw [h0] at h1; linear_combination h1
  exact dyck_table_values_of_amp_poly patternAmplitude_du (by decide) [1, -2, 1] [0, 0, 1] [1, -1]
    [1, 2, 4, 8, 17, 39, 94, 233, 588] (by rw [partialSeriesSum_succ, partialSeriesSum_zero]; ring)
    (by simp; linear_combination hu)
    (by simp; linear_combination (1 - (X : ℤ⟦X⟧)) * h0)
    (by decide) (by decide) (by decide)

/-- Table 1 row 3 (`1 ≤ n ≤ 9`) for `UUU, DDD`: `[1, 2, 5, 13, 35, 97, 274, 786, 2282]`. -/
theorem table1_dyck_uuu_ddd_values :
    ∀ π ∈ ([[.up, .up, .up], [.down, .down, .down]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
        [1, 2, 5, 13, 35, 97, 274, 786, 2282] := by
  have huuu : (List.range 9).map (fun i ↦ coeff (i + 1)
      (dyckConstrainedSeries ℤ [.up, .up, .up])) = [1, 2, 5, 13, 35, 97, 274, 786, 2282] := by
    rw [table_dyck_eq_dpTableCounts (by decide) 9]; decide
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact huuu
  · rw [show ([.down, .down, .down] : List SkewMotzkinStep) =
        reverseComplementWord [.up, .up, .up] by decide,
      dyckConstrainedSeries_reverseComplementWord]; exact huuu

/-- Table 1 row 4 (`1 ≤ n ≤ 9`) for `UDU, DUD`: `[1, 2, 4, 9, 22, 56, 146, 389, 1053]`. -/
theorem table1_dyck_udu_dud_values :
    ∀ π ∈ ([[.up, .down, .up], [.down, .up, .down]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
        [1, 2, 4, 9, 22, 56, 146, 389, 1053] := by
  have hudu : (List.range 9).map (fun i ↦ coeff (i + 1)
      (dyckConstrainedSeries ℤ [.up, .down, .up])) = [1, 2, 4, 9, 22, 56, 146, 389, 1053] := by
    rw [table_dyck_eq_dpTableCounts (by decide) 9]; decide
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact hudu
  · rw [show ([.down, .up, .down] : List SkewMotzkinStep) =
        reverseComplementWord [.up, .down, .up] by decide,
      dyckConstrainedSeries_reverseComplementWord]; exact hudu

/-- Table 1 row 5 (`1 ≤ n ≤ 9`) for `DUU, DDU`: `[1, 2, 5, 13, 34, 89, 234, 621, 1669]`. -/
theorem table1_dyck_duu_values :
    ∀ π ∈ ([[.down, .up, .up], [.down, .down, .up]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
        [1, 2, 5, 13, 34, 89, 234, 621, 1669] := by
  have hduu : (List.range 9).map (fun i ↦ coeff (i + 1)
      (dyckConstrainedSeries ℤ [.down, .up, .up])) = [1, 2, 5, 13, 34, 89, 234, 621, 1669] :=
    dyck_table_values_of_amp_poly patternAmplitude_duu (by decide) [1, -4, 4] [0, 0, 0, 1]
      [1, -3, 2] [1, 2, 5, 13, 34, 89, 234, 621, 1669]
      (by rw [partialSeriesSum_succ, partialSeriesSum_succ, partialSeriesSum_zero,
        dyckConstrainedFiberSeries_duu_one ℤ]; ring)
      (by simp; linear_combination mul_dyckConstrainedFiberSeries_duu_two ℤ)
      (by simp; linear_combination (2 * (X : ℤ⟦X⟧) - 1) * mul_dyckConstrainedFiberSeries_duu_zero ℤ)
      (by decide) (by decide) (by decide)
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact hduu
  · rw [← dyckConstrainedSeries_duu_eq_ddu ℤ]; exact hduu

/-- Complete verification of every row of Table 1 (Dyck paths). -/
theorem table1_dyck_all_rows :
    ((List.range 8).map (fun i ↦ coeff (i + 1) (dyckPathHeightSeries ℤ)) =
        [1, 2, 4, 9, 21, 51, 127, 323]) ∧
      (∀ π ∈ ([[.up], [.down], [.up, .down], [.up, .up], [.down, .down],
          [.up, .down, .down], [.up, .up, .down]] : List (List SkewMotzkinStep)),
        (List.range 8).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
          [1, 2, 4, 9, 21, 51, 127, 323]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ [.down, .up])) =
        [1, 2, 4, 8, 17, 39, 94, 233, 588]) ∧
      (∀ π ∈ ([[.up, .up, .up], [.down, .down, .down]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
          [1, 2, 5, 13, 35, 97, 274, 786, 2282]) ∧
      (∀ π ∈ ([[.up, .down, .up], [.down, .up, .down]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
          [1, 2, 4, 9, 22, 56, 146, 389, 1053]) ∧
      (∀ π ∈ ([[.down, .up, .up], [.down, .down, .up]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
          [1, 2, 5, 13, 34, 89, 234, 621, 1669]) :=
  ⟨table1_dyck_h_values.1, table1_dyck_motzkin_values, table1_dyck_du_values,
    table1_dyck_uuu_ddd_values, table1_dyck_udu_dud_values, table1_dyck_duu_values⟩

/-! ### Path-height lifts and Table 2 (Motzkin paths) -/

private lemma maxOrdinate_append (p₀ : ℤ × ℤ) (u v : List SkewMotzkinStep) :
    SkewMotzkinStep.maxOrdinate p₀.2 (u ++ v) =
      max (SkewMotzkinStep.maxOrdinate p₀.2 u)
        (SkewMotzkinStep.maxOrdinate (SkewMotzkinStep.endPoint p₀ u).2 v) := by
  refine le_antisymm (SkewMotzkinStep.maxOrdinate_le_iff.mpr fun pt hpt ↦
    (SkewMotzkinStep.mem_scanPoints_append.mp hpt).elim
      (le_max_of_le_left ∘ SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints)
      (le_max_of_le_right ∘ SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints)) (max_le ?_ ?_)
  · rcases SkewMotzkinStep.exists_mem_scanPoints_snd_eq_maxOrdinate p₀ u with ⟨pt, hpt, heq⟩
    exact heq ▸ SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints
      (SkewMotzkinStep.mem_scanPoints_append.mpr (Or.inl hpt))
  · rcases SkewMotzkinStep.exists_mem_scanPoints_snd_eq_maxOrdinate
      (SkewMotzkinStep.endPoint p₀ u) v with ⟨pt, hpt, heq⟩
    exact heq ▸ SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints
      (SkewMotzkinStep.mem_scanPoints_append.mpr (Or.inr hpt))

private lemma maxOrdinate_up_append_step (α : SkewMotzkinPath) {s : SkewMotzkinStep}
    (hs : s.dy ≤ 0) :
    SkewMotzkinStep.maxOrdinate 0 (.up :: (α.toList ++ [s])) = (α.pathHeight : ℤ) + 1 := by
  rw [SkewMotzkinStep.maxOrdinate_cons, zero_add, SkewMotzkinStep.dy_up,
    maxOrdinate_append (0, 1) α.toList [s]]
  have h1 : SkewMotzkinStep.maxOrdinate (0, 1).2 α.toList = (α.pathHeight : ℤ) + 1 := by
    simpa [SkewMotzkinPath.coe_pathHeight] using SkewMotzkinStep.maxOrdinate_add 0 1 α.toList
  have hend : (SkewMotzkinStep.endPoint (0, 1) α.toList).2 = 1 := by
    have hsh := SkewMotzkinStep.endPoint_add (0, 0) (0, 1) α.toList
    rw [show ((0 : ℤ), (0 : ℤ)) + (0, 1) = (0, 1) from rfl] at hsh
    rw [hsh]; simp [α.endPoint_snd]
  have h2 : SkewMotzkinStep.maxOrdinate (SkewMotzkinStep.endPoint (0, 1) α.toList).2 [s] ≤ 1 := by
    rw [hend, SkewMotzkinStep.maxOrdinate_cons, SkewMotzkinStep.maxOrdinate_nil]; omega
  rw [h1]; omega

private lemma pathHeight_flatCons (γ : SkewMotzkinPath) :
    (SkewMotzkinPath.flatCons γ).pathHeight = γ.pathHeight := Nat.cast_injective (R := ℤ) <| by
  rw [SkewMotzkinPath.coe_pathHeight, SkewMotzkinPath.toList_flatCons,
    SkewMotzkinStep.maxOrdinate_cons, zero_add, SkewMotzkinStep.dy_flat,
    ← SkewMotzkinPath.coe_pathHeight]; omega

private lemma pathHeight_archUD_zero (α : SkewMotzkinPath) :
    (SkewMotzkinPath.archUD α 0).pathHeight = α.pathHeight + 1 := Nat.cast_injective (R := ℤ) <| by
  rw [SkewMotzkinPath.coe_pathHeight, Nat.cast_add, Nat.cast_one,
    ← maxOrdinate_up_append_step α (s := .down) (by decide)]; simp [SkewMotzkinPath.toList_archUD]

private lemma pathHeight_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (SkewMotzkinPath.archUL α hα).pathHeight = α.pathHeight + 1 := Nat.cast_injective (R := ℤ) <| by
  rw [SkewMotzkinPath.coe_pathHeight, Nat.cast_add, Nat.cast_one,
    ← maxOrdinate_up_append_step α (s := .left) (by decide), SkewMotzkinPath.toList_archUL]

private lemma pathHeight_archUD (α β : SkewMotzkinPath) :
    (SkewMotzkinPath.archUD α β).pathHeight = max (α.pathHeight + 1) β.pathHeight :=
  Nat.cast_injective (R := ℤ) <| by
    have h := maxOrdinate_append (0, 0) (SkewMotzkinPath.archUD α 0).toList β.toList
    rw [SkewMotzkinPath.coe_pathHeight,
      show (SkewMotzkinPath.archUD α β).toList = (SkewMotzkinPath.archUD α 0).toList ++ β.toList by
        simp, h, ← SkewMotzkinPath.coe_pathHeight, (SkewMotzkinPath.archUD α 0).endPoint_snd,
      ← SkewMotzkinPath.coe_pathHeight, pathHeight_archUD_zero]
    simp only [Nat.cast_max, Nat.cast_add, Nat.cast_one]

private lemma pathHeight_archULF (α : SkewMotzkinPath) (hα : α ≠ 0) (γ : SkewMotzkinPath) :
    (SkewMotzkinPath.archULF α hα γ).pathHeight = max (α.pathHeight + 1) γ.pathHeight :=
  Nat.cast_injective (R := ℤ) <| by
    have h := maxOrdinate_append (0, 0) (SkewMotzkinPath.archUL α hα).toList
      (SkewMotzkinPath.flatCons γ).toList
    rw [SkewMotzkinPath.coe_pathHeight,
      show (SkewMotzkinPath.archULF α hα γ).toList =
        (SkewMotzkinPath.archUL α hα).toList ++ (SkewMotzkinPath.flatCons γ).toList by simp,
      h, ← SkewMotzkinPath.coe_pathHeight, (SkewMotzkinPath.archUL α hα).endPoint_snd,
      ← SkewMotzkinPath.coe_pathHeight, pathHeight_archUL, pathHeight_flatCons]
    simp only [Nat.cast_max, Nat.cast_add, Nat.cast_one]

private lemma up_height_one_iff (P : SkewMotzkinPath) :
    IsPatternHeightConstrained [.up] P ∧ P.patternHeight [.up] = 1 ↔
      (∃ α β, IsPatternHeightConstrained [.up] α ∧ α.patternHeight [.up] = 0 ∧
        IsPatternHeightConstrained [.up] β ∧ β.patternHeight [.up] ≤ 1 ∧
        P = SkewMotzkinPath.archUD α β) ∨
      (∃ (α : SkewMotzkinPath) (hα : α ≠ 0), IsPatternHeightConstrained [.up] α ∧
        α.patternHeight [.up] = 0 ∧ P = SkewMotzkinPath.archUL α hα) ∨
      (∃ (α : SkewMotzkinPath) (hα : α ≠ 0) (γ : SkewMotzkinPath),
        IsPatternHeightConstrained [.up] α ∧ α.patternHeight [.up] = 0 ∧
        IsPatternHeightConstrained [.up] γ ∧ γ.patternHeight [.up] = 0 ∧
        P = SkewMotzkinPath.archULF α hα γ) := by
  constructor
  · rcases hfr : SkewMotzkinPath.firstReturnEquiv P with
      _ | γ | ⟨α, β⟩ | ⟨α, hα⟩ | ⟨⟨α, hα⟩, γ⟩
    · obtain rfl : P = 0 := SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr
      rw [SkewMotzkinPath.patternHeight_zero]; omega
    · obtain rfl : P = SkewMotzkinPath.flatCons γ := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr
      rw [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        isPathHeightConstrained_flatCons, pathHeight_flatCons]; omega
    · obtain rfl : P = SkewMotzkinPath.archUD α β := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr
      rw [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        isPathHeightConstrained_archUD, pathHeight_archUD_zero, pathHeight_archUD]
      simp only [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up]
      exact fun ⟨⟨hβle, hαc, hβc⟩, hm⟩ ↦ Or.inl ⟨α, β, hαc, by omega, hβc, by omega, rfl⟩
    · obtain rfl : P = SkewMotzkinPath.archUL α hα := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr
      rw [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        isPathHeightConstrained_archUL, pathHeight_archUL]
      simp only [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up]
      exact fun ⟨hαc, hm⟩ ↦ Or.inr (Or.inl ⟨α, hα, hαc, by omega, rfl⟩)
    · obtain rfl : P = SkewMotzkinPath.archULF α hα γ := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr
      rw [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        isPathHeightConstrained_archULF, pathHeight_archULF]
      simp only [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up]
      exact fun ⟨⟨hγ0, hαc, hγc⟩, hm⟩ ↦ Or.inr (Or.inr ⟨α, hα, γ, hαc, by omega, hγc, hγ0, rfl⟩)
  · rintro (⟨α, β, hαc, hα0, hβc, hβle, rfl⟩ | ⟨α, hα, hαc, hα0, rfl⟩ |
      ⟨α, hα, γ, hαc, hα0, hγc, hγ0, rfl⟩) <;>
    simp only [← isPathHeightConstrained_iff_up, ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
      isPathHeightConstrained_archUD, isPathHeightConstrained_archUL,
      isPathHeightConstrained_archULF, pathHeight_archUD,
      pathHeight_archUL, pathHeight_archULF] at *
    exacts [⟨⟨by omega, hαc, hβc⟩, by omega⟩, ⟨hαc, by omega⟩, ⟨⟨hγ0, hαc, hγc⟩, by omega⟩]

private lemma not_up_flatPow : ∀ n : ℕ, ¬ [.up] <:+: (flatPow n).toList
  | 0 => by decide
  | n + 1 => by
    change ¬ [.up] <:+: (.flat :: (flatPow n).toList)
    rintro ⟨u, v, heq⟩; cases u with
    | nil => simp at heq
    | cons _ u' =>
      simp only [List.cons_append, List.cons.injEq] at heq; exact not_up_flatPow n ⟨u', v, heq.2⟩

private lemma eq_flatPow_of_not_up : ∀ {P : SkewMotzkinPath},
    ¬ [.up] <:+: P.toList → P = flatPow P.length :=
  fun {P} ↦ SkewMotzkinPath.firstReturnInduction
    (motive := fun P ↦ ¬ [.up] <:+: P.toList → P = flatPow P.length) (fun _ ↦ rfl)
    (fun γ ih hno ↦ by
      have hγ := ih fun ⟨u, v, heq⟩ ↦ hno ⟨.flat :: u, v, by simp [heq]⟩
      rw [SkewMotzkinPath.length_flatCons, flatPow, ← hγ])
    (fun α β _ _ hno ↦ absurd ⟨[], α.toList ++ .down :: β.toList, by simp⟩ hno)
    (fun α hne _ hno ↦ absurd ⟨[], α.toList ++ [.left], by simp⟩ hno)
    (fun α hne γ _ _ hno ↦ absurd ⟨[], α.toList ++ .left :: .flat :: γ.toList, by simp⟩ hno) P

private lemma up_height_one_series_of_no_skew {T : SkewMotzkinPath → Prop}
    (F : ℕ → Finset {P : SkewMotzkinPath // T P ∧ IsPatternHeightConstrained [.up] P})
    (ℓ : {P // T P ∧ IsPatternHeightConstrained [.up] P} → ℕ) (sh : ℕ)
    (hmem : ∀ n Q, Q ∈ F n ↔ ℓ Q = n)
    (hUD : ∀ α β, T (SkewMotzkinPath.archUD α β) ↔ T α ∧ T β)
    (hℓUD : ∀ (α β : {P // T P ∧ IsPatternHeightConstrained [.up] P}) hT,
      ℓ ⟨SkewMotzkinPath.archUD α.1 β.1, hT⟩ = ℓ α + ℓ β + sh)
    (hUL : ∀ α (hα : α ≠ 0), T (SkewMotzkinPath.archUL α hα) → α.patternHeight [.up] ≠ 0)
    (hULF : ∀ α (hα : α ≠ 0) γ, ¬ T (SkewMotzkinPath.archULF α hα γ)) {f₀ f₁ : ℤ⟦X⟧}
    (hf₀ : ∀ i, coeff i f₀ = (((F i).filter fun Q ↦ Q.1.patternHeight [.up] = 0).card : ℤ))
    (hf₁ : ∀ n, coeff n f₁ = (((F n).filter fun Q ↦ Q.1.patternHeight [.up] = 1).card : ℤ))
    (hsum : ∀ j, coeff j (f₀ + f₁) =
      (((F j).filter fun Q ↦ Q.1.patternHeight [.up] ≤ 1).card : ℤ)) :
    f₁ = X ^ sh * f₀ * (f₀ + f₁) :=
  archUD_series_eq F ℓ sh hmem (fun P ↦ P.1.patternHeight [.up] = 1)
    (fun α ↦ α.1.patternHeight [.up] = 0) (fun β ↦ β.1.patternHeight [.up] ≤ 1)
    (fun α β hα0 hβle ↦ ⟨⟨(hUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
      (isPatternHeightConstrained_archUD [.up] α.1 β.1).mpr
        ⟨by rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
          ← SkewMotzkinPath.pathHeight_eq_patternHeight_up, pathHeight_archUD_zero,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up]; omega, α.2.2, β.2.2⟩⟩,
      hℓUD α β _, by rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up, pathHeight_archUD,
        SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        SkewMotzkinPath.pathHeight_eq_patternHeight_up]; omega⟩)
    (fun P hP1 ↦ by
      rcases (up_height_one_iff P.1).mp ⟨P.2.2, hP1⟩ with
        ⟨α, β, hαc, hα0, hβc, hβle, heq⟩ | ⟨α, hα, _, hα0, heq⟩ | ⟨α, hα, γ, _, _, _, _, heq⟩
      · rcases (hUD α β).mp (heq ▸ P.2.1) with ⟨hαT, hβT⟩
        exact ⟨⟨α, hαT, hαc⟩, ⟨β, hβT, hβc⟩, hα0, hβle, heq⟩
      · exact absurd hα0 (hUL α hα (heq ▸ P.2.1))
      · exact absurd (heq ▸ P.2.1) (hULF α hα γ)) hf₁ hf₀ hsum

/-- Table 2 row 1 (`1 ≤ n ≤ 9`) for Motzkin paths under `U, D`:
`[1, 2, 3, 6, 11, 22, 43, 87, 176]` (OEIS `A026418`). -/
theorem table2_motzkin_up_values :
    ∀ π ∈ ([[.up], [.down]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
        [1, 2, 3, 6, 11, 22, 43, 87, 176] := by
  have hr1 : 1 ≤ patternAmplitude [.up] := by rw [patternAmplitude_up]
  have h0 : (1 - (X : ℤ⟦X⟧)) * motzkinConstrainedFiberSeries ℤ [.up] 0 = 1 :=
    one_sub_X_mul_fiber_zero_of_unique
      (fun m ↦ (finite_motzkinConstrainedPath [.up] m).toFinset) (fun Q ↦ Q.1.length)
      [.up] hr1 flatPow
      (fun m ↦ ⟨isMotzkin_flatPow m, isPatternHeightConstrained_of_not_infix (not_up_flatPow m)⟩)
      length_flatPow (fun _ _ ↦ by simp) not_up_flatPow
      (fun _ Q hs hno ↦ hs ▸ eq_flatPow_of_not_up hno)
      (coeff_motzkinConstrainedFiberSeries ℤ [.up] 0)
  have hfe : motzkinConstrainedFiberSeries ℤ [.up] 1 =
      X ^ 2 * motzkinConstrainedFiberSeries ℤ [.up] 0 *
        (motzkinConstrainedFiberSeries ℤ [.up] 0 + motzkinConstrainedFiberSeries ℤ [.up] 1) :=
    up_height_one_series_of_no_skew (fun m ↦ (finite_motzkinConstrainedPath [.up] m).toFinset)
      (fun Q ↦ Q.1.length) 2 (fun _ _ ↦ by simp) SkewMotzkinPath.isMotzkin_archUD
      (fun α β _ ↦ SkewMotzkinPath.length_archUD α.1 β.1)
      (fun α hα h ↦ absurd ((SkewMotzkinPath.isMotzkin_archUL_iff α hα).mp h) id)
      (fun α hα γ h ↦ absurd ((SkewMotzkinPath.isMotzkin_archULF_iff α hα γ).mp h) id)
      (coeff_motzkinConstrainedFiberSeries ℤ [.up] 0)
      (coeff_motzkinConstrainedFiberSeries ℤ [.up] 1)
      (fun j ↦ by rw [← partialSeriesSum_zero (motzkinConstrainedFiberSeries ℤ [.up]),
        ← partialSeriesSum_succ, funext (motzkinConstrainedFiberSeries_def ℤ [.up]),
        coeff_partialSeriesSum_statFiberSeries_eq_card_le])
  have hu : ((1 - (X : ℤ⟦X⟧)) * (1 - X - X ^ 2)) *
      motzkinConstrainedFiberSeries ℤ [.up] 1 = X ^ 2 := by
    have h1 : (1 - (X : ℤ⟦X⟧)) ^ 2 * motzkinConstrainedFiberSeries ℤ [.up] 1 =
        X ^ 2 * ((1 - X) * motzkinConstrainedFiberSeries ℤ [.up] 0) *
          ((1 - X) * motzkinConstrainedFiberSeries ℤ [.up] 0 +
            (1 - X) * motzkinConstrainedFiberSeries ℤ [.up] 1) := by
      linear_combination (1 - (X : ℤ⟦X⟧)) ^ 2 * hfe
    rw [h0] at h1; linear_combination h1
  have hup : (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.up])) =
      [1, 2, 3, 6, 11, 22, 43, 87, 176] :=
    mobius_table_values_of_clear_poly [0, 0, 1] [1, -2, 0, 1] [] [0, 0, 1] [1, -1, -1]
      [1, 2, 3, 6, 11, 22, 43, 87, 176] (v₀ := motzkinConstrainedFiberSeries ℤ [.up] 0)
      (by simpa [patternAmplitude_up] using
        isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries_of_one_le ℤ (π := [.up]) hr1)
      (by simp) (exists_coeff_partialSeriesSum_motzkinConstrainedFiberSeries_eq ℤ [.up])
      (by rw [partialSeriesSum_succ, partialSeriesSum_zero]; ring)
      (by simp; ring) (by simp)
      (by simp; linear_combination hu)
      (by simp; linear_combination (1 - (X : ℤ⟦X⟧) - X ^ 2) * h0)
      (by decide) (by decide) (by decide)
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact hup
  · rw [show ([.down] : List SkewMotzkinStep) = reverseComplementWord [.up] by decide,
      motzkinConstrainedSeries_reverseComplementWord]; exact hup

/-- Table 2 row 1 (`1 ≤ n ≤ 9`) for path height `h`: `[1, 2, 3, 6, 11, 22, 43, 87, 176]`. -/
theorem table2_motzkin_h_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinPathHeightSeries ℤ)) =
      [1, 2, 3, 6, 11, 22, 43, 87, 176] := by
  rw [motzkinPathHeightSeries_eq]
  exact table2_motzkin_up_values [.up] List.mem_cons_self

/-- Table 2 row 2 (`1 ≤ n ≤ 9`) for `F`: `[1, 2, 4, 8, 17, 36, 78, 170, 374]`. -/
theorem table2_motzkin_flat_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.flat])) =
      [1, 2, 4, 8, 17, 36, 78, 170, 374] := by
  rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide

/-- Table 2 row 3 (`1 ≤ n ≤ 9`) for `UU, DD`: `[1, 2, 4, 9, 20, 46, 107, 253, 604]`. -/
theorem table2_motzkin_uu_dd_values :
    ∀ π ∈ ([[.up, .up], [.down, .down]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
        [1, 2, 4, 9, 20, 46, 107, 253, 604] := by
  have huu : (List.range 9).map (fun i ↦ coeff (i + 1)
      (motzkinConstrainedSeries ℤ [.up, .up])) = [1, 2, 4, 9, 20, 46, 107, 253, 604] := by
    rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact huu
  · rw [show ([.down, .down] : List SkewMotzkinStep) = reverseComplementWord [.up, .up] by decide,
      motzkinConstrainedSeries_reverseComplementWord]; exact huu

/-- Table 2 row 4 (`1 ≤ n ≤ 9`) for `UD`: `[1, 2, 3, 7, 13, 29, 61, 138, 308]`. -/
theorem table2_motzkin_ud_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.up, .down])) =
      [1, 2, 3, 7, 13, 29, 61, 138, 308] := by
  rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide

/-- Table 2 row 5 (`1 ≤ n ≤ 9`) for `DU`: `[1, 2, 4, 9, 20, 46, 107, 252, 599]`. -/
theorem table2_motzkin_du_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.down, .up])) =
      [1, 2, 4, 9, 20, 46, 107, 252, 599] := by
  rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide

/-- Table 2 row 6 (`1 ≤ n ≤ 9`) for `UF, FD`: `[1, 2, 4, 8, 17, 37, 82, 185, 422]`. -/
theorem table2_motzkin_uf_fd_values :
    ∀ π ∈ ([[.up, .flat], [.flat, .down]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
        [1, 2, 4, 8, 17, 37, 82, 185, 422] := by
  have huf : (List.range 9).map (fun i ↦ coeff (i + 1)
      (motzkinConstrainedSeries ℤ [.up, .flat])) = [1, 2, 4, 8, 17, 37, 82, 185, 422] := by
    rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact huf
  · rw [← motzkinConstrainedSeries_uf_eq_fd ℤ]; exact huf

/-- Table 2 row 7 (`1 ≤ n ≤ 9`) for `DF, FU`: `[1, 2, 4, 8, 17, 36, 79, 175, 395]`. -/
theorem table2_motzkin_df_fu_values :
    ∀ π ∈ ([[.down, .flat], [.flat, .up]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
        [1, 2, 4, 8, 17, 36, 79, 175, 395] := by
  have hdf : (List.range 9).map (fun i ↦ coeff (i + 1)
      (motzkinConstrainedSeries ℤ [.down, .flat])) = [1, 2, 4, 8, 17, 36, 79, 175, 395] := by
    rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact hdf
  · rw [show ([.flat, .up] : List SkewMotzkinStep) =
        reverseComplementWord [.down, .flat] by decide,
      motzkinConstrainedSeries_reverseComplementWord]; exact hdf

/-- Table 2 row 8 (`1 ≤ n ≤ 9`) for `FF`: `[1, 2, 4, 9, 20, 47, 111, 268, 653]`. -/
theorem table2_motzkin_ff_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.flat, .flat])) =
      [1, 2, 4, 9, 20, 47, 111, 268, 653] := by
  rw [table_motzkin_eq_dpTableCounts (by decide) 9]; decide

/-- Complete verification of every row of Table 2 (Motzkin paths). -/
theorem table2_motzkin_all_rows :
    ((List.range 9).map (fun i ↦ coeff (i + 1) (motzkinPathHeightSeries ℤ)) =
        [1, 2, 3, 6, 11, 22, 43, 87, 176]) ∧
      (∀ π ∈ ([[.up], [.down]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
          [1, 2, 3, 6, 11, 22, 43, 87, 176]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.flat])) =
        [1, 2, 4, 8, 17, 36, 78, 170, 374]) ∧
      (∀ π ∈ ([[.up, .up], [.down, .down]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
          [1, 2, 4, 9, 20, 46, 107, 253, 604]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.up, .down])) =
        [1, 2, 3, 7, 13, 29, 61, 138, 308]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.down, .up])) =
        [1, 2, 4, 9, 20, 46, 107, 252, 599]) ∧
      (∀ π ∈ ([[.up, .flat], [.flat, .down]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
          [1, 2, 4, 8, 17, 37, 82, 185, 422]) ∧
      (∀ π ∈ ([[.down, .flat], [.flat, .up]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
          [1, 2, 4, 8, 17, 36, 79, 175, 395]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ [.flat, .flat])) =
        [1, 2, 4, 9, 20, 47, 111, 268, 653]) :=
  ⟨table2_motzkin_h_values, table2_motzkin_up_values, table2_motzkin_flat_values,
    table2_motzkin_uu_dd_values, table2_motzkin_ud_values, table2_motzkin_du_values,
    table2_motzkin_uf_fd_values, table2_motzkin_df_fu_values, table2_motzkin_ff_values⟩

/-! ### Table 3 (Skew Dyck paths) and Table 4 (Skew Motzkin paths) -/

private lemma up_infix_of_isSkewDyck_ne_zero {P : SkewMotzkinPath} (hP : P.IsSkewDyck)
    (hne : P ≠ 0) : [.up] <:+: P.toList := by
  rcases (SkewMotzkinPath.isSkewDyck_iff_firstReturn P).mp hP with
    rfl | ⟨α, β, _, _, rfl⟩ | ⟨α, hα, _, rfl⟩
  exacts [absurd rfl hne, ⟨[], α.toList ++ .down :: β.toList, by simp⟩,
    ⟨[], α.toList ++ [.left], by simp⟩]

/-- Table 3 row 1 (`1 ≤ n ≤ 9`) for skew Dyck paths under `π = [.up]` ($U$):
`[1, 3, 8, 23, 68, 211, 668, 2169, 7145]`. -/
theorem table3_skewDyck_up_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.up])) =
      [1, 3, 8, 23, 68, 211, 668, 2169, 7145] := by
  have hr1 : 1 ≤ patternAmplitude [.up] := by rw [patternAmplitude_up]
  have h0 : skewDyckConstrainedFiberSeries ℤ [.up] 0 = 1 :=
    fiberSeries_zero_eq_one (fun m ↦ (finite_skewDyckConstrainedPath [.up] m).toFinset)
      (fun Q ↦ Q.1.semilength) [.up] (fun _ _ ↦ by simp)
      (coeff_skewDyckConstrainedFiberSeries ℤ [.up] 0)
      ⟨SkewMotzkinPath.isSkewDyck_zero, isPatternHeightConstrained_zero [.up]⟩ rfl
      (fun Q hs ↦ (SkewMotzkinPath.length_eq_zero_iff Q.1).mp
        (by rw [← Q.2.1.two_mul_semilength_eq_length, hs]))
      (fun _ Q hs h0 ↦ absurd (up_infix_of_isSkewDyck_ne_zero Q.2.1 (fun hQ0 ↦ by
        rw [hQ0, SkewMotzkinPath.semilength_zero] at hs; omega))
        ((SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp h0))
  have hfe : skewDyckConstrainedFiberSeries ℤ [.up] 1 =
      X ^ 1 * skewDyckConstrainedFiberSeries ℤ [.up] 0 *
        (skewDyckConstrainedFiberSeries ℤ [.up] 0 + skewDyckConstrainedFiberSeries ℤ [.up] 1) :=
    up_height_one_series_of_no_skew (fun m ↦ (finite_skewDyckConstrainedPath [.up] m).toFinset)
      (fun Q ↦ Q.1.semilength) 1 (fun _ _ ↦ by simp) SkewMotzkinPath.isSkewDyck_archUD
      (fun α β _ ↦ SkewMotzkinPath.semilength_archUD α.1 β.1)
      (fun α hα h h0 ↦ absurd (up_infix_of_isSkewDyck_ne_zero
        ((SkewMotzkinPath.isSkewDyck_archUL α hα).mp h) hα)
        ((SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr1).mp h0))
      (fun α hα γ h ↦ absurd ((SkewMotzkinPath.isSkewDyck_archULF_iff α hα γ).mp h) id)
      (coeff_skewDyckConstrainedFiberSeries ℤ [.up] 0)
      (coeff_skewDyckConstrainedFiberSeries ℤ [.up] 1)
      (fun j ↦ by rw [← partialSeriesSum_zero (skewDyckConstrainedFiberSeries ℤ [.up]),
        ← partialSeriesSum_succ, funext (skewDyckConstrainedFiberSeries_def ℤ [.up]),
        coeff_partialSeriesSum_statFiberSeries_eq_card_le])
  exact mobius_table_values_of_clear_poly [0, 1] [1, -1] [1, -1] [0, 1] [1, -1]
    [1, 3, 8, 23, 68, 211, 668, 2169, 7145] (v₀ := skewDyckConstrainedFiberSeries ℤ [.up] 0)
    (by simpa [patternAmplitude_up] using
      isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries ℤ (π := [.up]) hr1)
    constantCoeff_X (exists_coeff_partialSeriesSum_skewDyckConstrainedFiberSeries_eq ℤ [.up])
    (by rw [partialSeriesSum_succ, partialSeriesSum_zero]; ring)
    (by simp) (by rw [mul_one])
    (by rw [h0, pow_one, mul_one] at hfe; simp; linear_combination hfe)
    (by rw [h0, mul_one]) (by decide) (by decide) (by decide)

/-- Table 3 row 1 (`1 ≤ n ≤ 9`) for path height `h`:
`[1, 3, 8, 23, 68, 211, 668, 2169, 7145]`. -/
theorem table3_skewDyck_h_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckPathHeightSeries ℤ)) =
      [1, 3, 8, 23, 68, 211, 668, 2169, 7145] := by
  rw [skewDyckPathHeightSeries_eq]
  exact table3_skewDyck_up_values

/-- Table 3 row 1 (`1 ≤ n ≤ 9`) for `U, D, UU, UD`:
`[1, 3, 8, 23, 68, 211, 668, 2169, 7145]`. -/
theorem table3_skewDyck_group1_values :
    ∀ π ∈ ([[.up], [.down], [.up, .up], [.up, .down]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ π)) =
        [1, 3, 8, 23, 68, 211, 668, 2169, 7145] := by
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl | rfl | rfl
  · exact table3_skewDyck_up_values
  · rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide
  · rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide
  · rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide

/-- Table 3 row 2 (`1 ≤ n ≤ 9`) for `L, DL`:
`[1, 3, 9, 28, 91, 307, 1062, 3748, 13429]`. -/
theorem table3_skewDyck_l_dl_values :
    ∀ π ∈ ([[.left], [.down, .left]] : List (List SkewMotzkinStep)),
      (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ π)) =
        [1, 3, 9, 28, 91, 307, 1062, 3748, 13429] := by
  intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl
  · rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide
  · rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide

/-- Table 3 row 3 (`1 ≤ n ≤ 9`) for `DD`:
`[1, 3, 9, 29, 96, 327, 1136, 4014, 14365]`. -/
theorem table3_skewDyck_dd_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.down, .down])) =
      [1, 3, 9, 29, 96, 327, 1136, 4014, 14365] := by
  rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide

/-- Table 3 row 4 (`1 ≤ n ≤ 9`) for `DU`:
`[1, 3, 9, 27, 82, 255, 813, 2655, 8847]`. -/
theorem table3_skewDyck_du_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.down, .up])) =
      [1, 3, 9, 27, 82, 255, 813, 2655, 8847] := by
  rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide

/-- Table 3 row 5 (`1 ≤ n ≤ 9`) for `LD`:
`[1, 3, 10, 35, 126, 463, 1728, 6529, 24916]`. -/
theorem table3_skewDyck_ld_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.left, .down])) =
      [1, 3, 10, 35, 126, 463, 1728, 6529, 24916] := by
  rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide

/-- Table 3 row 6 (`1 ≤ n ≤ 9`) for `LL`:
`[1, 3, 10, 35, 128, 485, 1890, 7531, 30545]`. -/
theorem table3_skewDyck_ll_values :
    (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.left, .left])) =
      [1, 3, 10, 35, 128, 485, 1890, 7531, 30545] := by
  rw [table_skewDyck_eq_dpTableCounts (by decide) 9]; decide

/-- Complete verification of every row of Table 3 (skew Dyck paths). -/
theorem table3_skewDyck_all_rows :
    ((List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckPathHeightSeries ℤ)) =
        [1, 3, 8, 23, 68, 211, 668, 2169, 7145]) ∧
      (∀ π ∈ ([[.up], [.down], [.up, .up], [.up, .down]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ π)) =
          [1, 3, 8, 23, 68, 211, 668, 2169, 7145]) ∧
      (∀ π ∈ ([[.left], [.down, .left]] : List (List SkewMotzkinStep)),
        (List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ π)) =
          [1, 3, 9, 28, 91, 307, 1062, 3748, 13429]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.down, .down])) =
        [1, 3, 9, 29, 96, 327, 1136, 4014, 14365]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.down, .up])) =
        [1, 3, 9, 27, 82, 255, 813, 2655, 8847]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.left, .down])) =
        [1, 3, 10, 35, 126, 463, 1728, 6529, 24916]) ∧
      ((List.range 9).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ [.left, .left])) =
        [1, 3, 10, 35, 128, 485, 1890, 7531, 30545]) :=
  ⟨table3_skewDyck_h_values, table3_skewDyck_group1_values, table3_skewDyck_l_dl_values,
    table3_skewDyck_dd_values, table3_skewDyck_du_values, table3_skewDyck_ld_values,
    table3_skewDyck_ll_values⟩

private lemma skewMotzkinConstrainedFiberSeries_up_one_functional_eq :
    skewMotzkinConstrainedFiberSeries ℤ [.up] 1 =
      X ^ 2 * skewMotzkinConstrainedFiberSeries ℤ [.up] 0 *
        (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 +
          skewMotzkinConstrainedFiberSeries ℤ [.up] 1) +
      X ^ 2 * (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - 1) +
      X ^ 3 * (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - 1) *
        skewMotzkinConstrainedFiberSeries ℤ [.up] 0 := by
  let F := fun n ↦ (finite_skewMotzkinConstrainedPath [.up] n).toFinset
  let P_ud : SkewMotzkinConstrainedPath [.up] → Prop :=
    fun P ↦ P.1.patternHeight [.up] = 1 ∧ ∃ α β, P.1 = SkewMotzkinPath.archUD α β
  let P_ulf : SkewMotzkinConstrainedPath [.up] → Prop :=
    fun P ↦ P.1.patternHeight [.up] = 1 ∧ ∃ α hα γ, P.1 = SkewMotzkinPath.archULF α hα γ
  let P_ul : SkewMotzkinConstrainedPath [.up] → Prop :=
    fun P ↦ P.1.patternHeight [.up] = 1 ∧ ∃ α hα, P.1 = SkewMotzkinPath.archUL α hα
  let _ : DecidablePred P_ud := Classical.decPred _
  let _ : DecidablePred P_ulf := Classical.decPred _
  let _ : DecidablePred P_ul := Classical.decPred _
  let s_ud : ℤ⟦X⟧ := mk fun n ↦ (((F n).filter P_ud).card : ℤ)
  let s_ulf : ℤ⟦X⟧ := mk fun n ↦ (((F n).filter P_ulf).card : ℤ)
  let s_ul : ℤ⟦X⟧ := mk fun n ↦ (((F n).filter P_ul).card : ℤ)
  have hmem : ∀ n Q, Q ∈ F n ↔ Q.1.length = n := fun _ _ ↦ by simp [F]
  have hA₀' : ∀ i, coeff i (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - 1) =
      (((F i).filter fun α ↦ α.1.patternHeight [.up] = 0 ∧ α.1 ≠ 0).card : ℤ) :=
    coeff_fiberZero_sub_one F (fun Q ↦ Q.1.length) [.up] hmem
      (coeff_skewMotzkinConstrainedFiberSeries ℤ [.up] 0) (isPatternHeightConstrained_zero [.up])
      rfl (fun Q ↦ ⟨(SkewMotzkinPath.length_eq_zero_iff Q.1).mp, fun h ↦ by simp [h]⟩)
  have h_ud : s_ud = X ^ 2 * skewMotzkinConstrainedFiberSeries ℤ [.up] 0 *
      (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 + skewMotzkinConstrainedFiberSeries ℤ [.up] 1) :=
    archOp_series_eq F (fun Q ↦ Q.1.length) 2 hmem P_ud
      (fun α ↦ α.1.patternHeight [.up] = 0) (fun β ↦ β.1.patternHeight [.up] ≤ 1)
      (fun α β _ _ ↦ SkewMotzkinPath.archUD α.1 β.1)
      (fun _ _ _ _ _ _ _ _ h ↦ let ⟨h₁, h₂⟩ := archUD_eq_archUD_iff.mp h
        ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
      (fun α β hα0 hβle ↦ ⟨(isPatternHeightConstrained_archUD [.up] α.1 β.1).mpr
        ⟨by rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
          ← SkewMotzkinPath.pathHeight_eq_patternHeight_up, pathHeight_archUD_zero,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up]; omega, α.2, β.2⟩,
        SkewMotzkinPath.length_archUD α.1 β.1,
        ⟨by rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up, pathHeight_archUD,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up]; omega, α.1, β.1, rfl⟩⟩)
      (fun P ⟨hP1, α, β, heq⟩ ↦ by
        rcases (up_height_one_iff P.1).mp ⟨P.2, hP1⟩ with
          ⟨α', β', hαc, hα0, hβc, hβle, heq'⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
        · rcases archUD_eq_archUD_iff.mp (heq.symm.trans heq') with ⟨rfl, rfl⟩
          exact ⟨⟨α, hαc⟩, ⟨β, hβc⟩, hα0, hβle, heq⟩
        · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans h)) (by simp)
        · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans h)) (by simp))
      (fun _ ↦ by simp [s_ud]) (coeff_skewMotzkinConstrainedFiberSeries ℤ [.up] 0)
      (fun j ↦ by
        rw [← partialSeriesSum_zero (skewMotzkinConstrainedFiberSeries ℤ [.up]),
          ← partialSeriesSum_succ, funext (skewMotzkinConstrainedFiberSeries_def ℤ [.up]),
          coeff_partialSeriesSum_statFiberSeries_eq_card_le])
  have h_ulf : s_ulf = X ^ 3 * (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - 1) *
      skewMotzkinConstrainedFiberSeries ℤ [.up] 0 :=
    archOp_series_eq F (fun Q ↦ Q.1.length) 3 hmem P_ulf
      (fun α ↦ α.1.patternHeight [.up] = 0 ∧ α.1 ≠ 0) (fun γ ↦ γ.1.patternHeight [.up] = 0)
      (fun α γ hα _ ↦ SkewMotzkinPath.archULF α.1 hα.2 γ.1)
      (fun _ _ _ _ _ _ _ _ h ↦ by
        have h1 := congrArg SkewMotzkinPath.firstReturnEquiv h
        simp only [SkewMotzkinPath.firstReturnEquiv_archULF, Sum.inr.injEq, Prod.mk.injEq,
          Subtype.mk.injEq] at h1; exact ⟨Subtype.ext h1.1, Subtype.ext h1.2⟩)
      (fun α γ hα hγ ↦ ⟨(isPatternHeightConstrained_archULF [.up] α.1 hα.2 γ.1).mpr
        ⟨hγ, α.2, γ.2⟩, SkewMotzkinPath.length_archULF α.1 hα.2 γ.1,
        ⟨by rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up, pathHeight_archULF,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up]; omega, α.1, hα.2, γ.1, rfl⟩⟩)
      (fun P ⟨hP1, α, hα, γ, heq⟩ ↦ by
        rcases (up_height_one_iff P.1).mp ⟨P.2, hP1⟩ with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨α', hα', γ', hαc, hα0, hγc, hγ0, heq'⟩
        · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans h)) (by simp)
        · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans h)) (by simp)
        · have h1 := congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans heq')
          simp only [SkewMotzkinPath.firstReturnEquiv_archULF, Sum.inr.injEq, Prod.mk.injEq,
            Subtype.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
          exact ⟨⟨α, hαc⟩, ⟨γ, hγc⟩, ⟨hα0, hα⟩, hγ0, heq⟩)
      (fun _ ↦ by simp [s_ulf]) hA₀' (coeff_skewMotzkinConstrainedFiberSeries ℤ [.up] 0)
  have h_ul : s_ul = X ^ 2 * (skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - 1) :=
    archUL_series_eq F (fun Q ↦ Q.1.length) hmem P_ul
      (fun α ↦ α.1.patternHeight [.up] = 0 ∧ α.1 ≠ 0) (fun _ h ↦ h.2)
      (fun α hα ↦ ⟨(isPatternHeightConstrained_archUL [.up] α.1 hα.2).mpr α.2,
        SkewMotzkinPath.length_archUL α.1 hα.2,
        ⟨by rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up, pathHeight_archUL,
          SkewMotzkinPath.pathHeight_eq_patternHeight_up]; omega, α.1, hα.2, rfl⟩⟩)
      (fun P ⟨hP1, α, hα, heq⟩ ↦ by
        rcases (up_height_one_iff P.1).mp ⟨P.2, hP1⟩ with
          ⟨_, _, _, _, _, _, h⟩ | ⟨α', hα', hαc, hα0, heq'⟩ | ⟨_, _, _, _, _, _, _, h⟩
        · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans h)) (by simp)
        · have h1 := congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans heq')
          simp only [SkewMotzkinPath.firstReturnEquiv_archUL, Sum.inr.injEq, Sum.inl.injEq,
            Subtype.mk.injEq] at h1; subst h1; exact ⟨⟨α, hαc⟩, hα, ⟨hα0, hα⟩, heq⟩
        · exact absurd (congrArg SkewMotzkinPath.firstReturnEquiv (heq.symm.trans h)) (by simp))
      (fun _ ↦ by simp [s_ul]) hA₀'
  have hsum : skewMotzkinConstrainedFiberSeries ℤ [.up] 1 = s_ud + s_ulf + s_ul := by
    ext n; simp only [coeff_skewMotzkinConstrainedFiberSeries, map_add, s_ud, s_ulf, s_ul, coeff_mk]
    let S := (F n).filter fun P ↦ P.1.patternHeight [.up] = 1
    have hp : ∀ (Q : SkewMotzkinConstrainedPath [.up] → Prop) [DecidablePred Q],
        (∀ P, Q P → P.1.patternHeight [.up] = 1) → S.filter Q = (F n).filter Q := fun Q _ hQ ↦ by
      ext P; simp only [S, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hQ P h.2⟩, h.2⟩⟩
    have hc := card_filter_three S P_ud P_ulf P_ul
      (fun P hP ↦ by
        rcases (up_height_one_iff P.1).mp ⟨P.2, (Finset.mem_filter.mp hP).2⟩ with
          ⟨α, β, _, _, _, _, heq⟩ | ⟨α, hα, _, _, heq⟩ | ⟨α, hα, γ, _, _, _, _, heq⟩
        exacts [Or.inl ⟨(Finset.mem_filter.mp hP).2, α, β, heq⟩,
          Or.inr (Or.inr ⟨(Finset.mem_filter.mp hP).2, α, hα, heq⟩),
          Or.inr (Or.inl ⟨(Finset.mem_filter.mp hP).2, α, hα, γ, heq⟩)])
      (fun _ _ ⟨_, _, _, h1⟩ ⟨_, _, _, _, h2⟩ ↦
        absurd (congrArg SkewMotzkinPath.firstReturnEquiv (h1.symm.trans h2)) (by simp))
      (fun _ _ ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩ ↦
        absurd (congrArg SkewMotzkinPath.firstReturnEquiv (h1.symm.trans h2)) (by simp))
      (fun _ _ ⟨_, _, _, _, h1⟩ ⟨_, _, _, h2⟩ ↦
        absurd (congrArg SkewMotzkinPath.firstReturnEquiv (h1.symm.trans h2)) (by simp))
    rw [hp P_ud (fun _ h ↦ h.1), hp P_ulf (fun _ h ↦ h.1), hp P_ul (fun _ h ↦ h.1)] at hc
    exact_mod_cast hc
  calc skewMotzkinConstrainedFiberSeries ℤ [.up] 1 = s_ud + s_ulf + s_ul := hsum
    _ = _ := by rw [h_ud, h_ulf, h_ul]; ring

/-- Table 4 row 1 (`1 ≤ n ≤ 11`) for skew Motzkin paths under `π = [.up]` ($U$):
`[1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820]`. -/
theorem table4_skewMotzkin_up_values :
    (List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.up])) =
      [1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820] := by
  have hr1 : 1 ≤ patternAmplitude [.up] := by rw [patternAmplitude_up]
  have h0 : (1 - (X : ℤ⟦X⟧)) * skewMotzkinConstrainedFiberSeries ℤ [.up] 0 = 1 :=
    one_sub_X_mul_fiber_zero_of_unique
      (fun m ↦ (finite_skewMotzkinConstrainedPath [.up] m).toFinset) (fun Q ↦ Q.1.length)
      [.up] hr1 flatPow (fun m ↦ isPatternHeightConstrained_of_not_infix (not_up_flatPow m))
      length_flatPow (fun _ _ ↦ by simp) not_up_flatPow
      (fun _ Q hs hno ↦ hs ▸ eq_flatPow_of_not_up hno)
      (coeff_skewMotzkinConstrainedFiberSeries ℤ [.up] 0)
  have hfe := skewMotzkinConstrainedFiberSeries_up_one_functional_eq
  have hu : ((1 - (X : ℤ⟦X⟧)) * (1 - 2 * X + X ^ 3)) *
      skewMotzkinConstrainedFiberSeries ℤ [.up] 1 = X ^ 2 * (1 - X ^ 2) := by
    have h1 : (1 - (X : ℤ⟦X⟧)) ^ 2 * skewMotzkinConstrainedFiberSeries ℤ [.up] 1 =
        X ^ 2 * ((1 - X) * skewMotzkinConstrainedFiberSeries ℤ [.up] 0) *
          ((1 - X) * skewMotzkinConstrainedFiberSeries ℤ [.up] 0 +
            (1 - X) * skewMotzkinConstrainedFiberSeries ℤ [.up] 1) +
        X ^ 2 * (1 - X) * ((1 - X) * skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - (1 - X)) +
        X ^ 3 * ((1 - X) * skewMotzkinConstrainedFiberSeries ℤ [.up] 0 - (1 - X)) *
          ((1 - X) * skewMotzkinConstrainedFiberSeries ℤ [.up] 0) := by
      linear_combination (1 - (X : ℤ⟦X⟧)) ^ 2 * hfe
    rw [h0] at h1; linear_combination (1 - (X : ℤ⟦X⟧)) * h1
  exact mobius_table_values_of_clear_poly [0, 0, 1] [1, -3, 2, 1, -1] [1, -2, 0, 1]
    [0, 0, 1, 0, -1] [1, -2, 0, 1] [1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820]
    (v₀ := skewMotzkinConstrainedFiberSeries ℤ [.up] 0)
    (by simpa [patternAmplitude_up] using
      isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries_of_one_le ℤ (π := [.up]) hr1)
    (by simp) (exists_coeff_partialSeriesSum_skewMotzkinConstrainedFiberSeries_eq ℤ [.up])
    (by rw [partialSeriesSum_succ, partialSeriesSum_zero]; ring)
    (by simp; ring)
    (by simp; linear_combination (X * (1 - 2 * (X : ℤ⟦X⟧) + X ^ 3)) * h0)
    (by simp; linear_combination hu)
    (by simp; linear_combination (1 - 2 * (X : ℤ⟦X⟧) + X ^ 3) * h0)
    (by decide) (by decide) (by decide)

/-- Table 4 row 1 (`1 ≤ n ≤ 11`) for path height `h`:
`[1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820]`. -/
theorem table4_skewMotzkin_h_values :
    (List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinPathHeightSeries ℤ)) =
      [1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820] := by
  rw [skewMotzkinPathHeightSeries_eq]
  exact table4_skewMotzkin_up_values

/-- Table 4 row 2 (`1 ≤ n ≤ 11`) for `D`:
`[1, 2, 4, 10, 23, 55, 131, 318, 774, 1899, 4678]`. -/
theorem table4_skewMotzkin_down_values :
    (List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.down])) =
      [1, 2, 4, 10, 23, 55, 131, 318, 774, 1899, 4678] := by
  rw [table_skewMotzkin_eq_dpTableCounts (by decide) 11]; decide

/-- Table 4 row 3 (`1 ≤ n ≤ 11`) for `F`:
`[1, 2, 5, 11, 27, 64, 157, 383, 946, 2347, 5854]`. -/
theorem table4_skewMotzkin_flat_values :
    (List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.flat])) =
      [1, 2, 5, 11, 27, 64, 157, 383, 946, 2347, 5854] := by
  rw [table_skewMotzkin_eq_dpTableCounts (by decide) 11]; decide

/-- Table 4 row 4 (`1 ≤ n ≤ 11`) for `L`:
`[1, 2, 5, 12, 30, 76, 196, 513, 1359, 3639, 9831]`. -/
theorem table4_skewMotzkin_left_values :
    (List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.left])) =
      [1, 2, 5, 12, 30, 76, 196, 513, 1359, 3639, 9831] := by
  rw [table_skewMotzkin_eq_dpTableCounts (by decide) 11]; decide

/-- Complete verification of every row of Table 4 (skew Motzkin paths). -/
theorem table4_skewMotzkin_all_rows :
    ((List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinPathHeightSeries ℤ)) =
        [1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820]) ∧
      ((List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.up])) =
        [1, 2, 4, 9, 20, 45, 101, 229, 524, 1211, 2820]) ∧
      ((List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.down])) =
        [1, 2, 4, 10, 23, 55, 131, 318, 774, 1899, 4678]) ∧
      ((List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.flat])) =
        [1, 2, 5, 11, 27, 64, 157, 383, 946, 2347, 5854]) ∧
      ((List.range 11).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ [.left])) =
        [1, 2, 5, 12, 30, 76, 196, 513, 1359, 3639, 9831]) :=
  ⟨table4_skewMotzkin_h_values, table4_skewMotzkin_up_values, table4_skewMotzkin_down_values,
    table4_skewMotzkin_flat_values, table4_skewMotzkin_left_values⟩

end Papers.arxiv_2110_02831
