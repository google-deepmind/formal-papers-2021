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

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2110_02831.ExplicitExamples

/-!
# Section 4 Enumerative Observations: Fibonacci `A000071` and Generalized Catalan `A004148`

Formalization of the two Section 4 enumerative observations in Jean-Luc Baril and Sergey Kirgizov,
*Lattice paths with a first return decomposition constrained by the maximal height of a pattern*
(`arXiv:2110.02831v2`), under standard Lean axioms:

1. **Fibonacci minus one (OEIS `A000071`)**: for $\pi = UU$ (and $\pi = UUD$), the number of
   semilength-$n$ Dyck paths in $\mathcal{D}^{h_{UU}, \ge}$ satisfying $h_{UU}(P) = 2$ equals
   $F_{n+1} - 1$.
2. **Generalized Catalan numbers (OEIS `A004148`)**: the subset of Dyck paths in
   $\mathcal{D}^{h_{UU}, \ge}$ avoiding the factor $UDU$ satisfies the anchored Möbius recurrence
   (``) at $r = 2, p = X, q = 0$ with $F_0 = 1 + X$, $F_1 = 0$, $F_2 = X^2 / (1 - X)$,
   yielding the quadratic functional equation $G(X) = 1 + X G(X) + X^2 G(X)(G(X) - 1)$ of the
   generalized Catalan / peak-less Motzkin sequence `A004148`.

## Source correspondence (`arXiv:2110.02831v2`)

- Section 4, `A004148` generalized Catalan remark (`π = UU` avoiding `UDU`, L627–632):
  `DyckUUAvoidingUDUPath`, `finite_dyckUUAvoidingUDUPath`, `dyckUUAvoidingUDUSeries`,
  `dyckUUAvoidingUDUFiberSeries`, `dyckUUAvoidingUDUFiberSeries_zero`,
  `dyckUUAvoidingUDUFiberSeries_one`, `mul_dyckUUAvoidingUDUFiberSeries_two`,
  `isAnchoredMobiusRecurrence_dyckUUAvoidingUDUFiberSeries`, `dyckUUAvoidingUDUSeries_quadratic`,
  `dyckUUAvoidingUDUSeries_functional_eq`, `coeff_dyckUUAvoidingUDUSeries_values`.
- Section 4, `A000071` Fibonacci remark (`π = UU`, $h_{UU} = 2$, L639–642):
  `coeff_dyckConstrainedFiberSeries_uud_two_eq_fib_sub_one`,
  `coeff_dyckConstrainedFiberSeries_uu_two_eq_fib_sub_one`,
  `coeff_succ_dyckConstrainedFiberSeries_uu_two_eq_fib_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

private lemma isUnit_one_sub_X (R : Type*) [CommRing R] : IsUnit (1 - (X : R⟦X⟧)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

private lemma isUnit_one_add_X (R : Type*) [CommRing R] : IsUnit (1 + (X : R⟦X⟧)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

private lemma isUnit_uud_denom (R : Type*) [CommRing R] :
    IsUnit (((X : R⟦X⟧) - 1) * (X ^ 2 + X - 1)) :=
  isUnit_iff_constantCoeff.mpr (by simp)

private lemma eq_of_unit_mul_eq {α : Type*} [CommRing α] {d a b num : α} (hd : IsUnit d)
    (ha : d * a = num) (hb : d * b = num) : a = b :=
  sub_eq_zero.mp <| hd.mul_right_eq_zero.mp <| by rw [mul_sub, ha, hb, sub_self]

/-! ### OEIS `A000071` (Fibonacci minus one) for `h_{UU} = 2` -/

private lemma one_le_fib_succ : ∀ n : ℕ, 1 ≤ Nat.fib (n + 1)
  | 0 => le_rfl
  | m + 1 => by rw [Nat.fib_add_two]; have := one_le_fib_succ m; omega

/-- Fibonacci formula for `A_2(X)` of `π = [.up, .up, .down]`:
`[X^n] A_2(X) = Nat.fib (n + 1) - 1` (OEIS `A000071`). -/
theorem coeff_dyckConstrainedFiberSeries_uud_two_eq_fib_sub_one (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedFiberSeries R [.up, .up, .down] 2) =
      ((Nat.fib (n + 1) - 1 : ℕ) : R) := by
  let F : ℤ⟦X⟧ := mk fun m ↦ ((Nat.fib (m + 1) - 1 : ℕ) : ℤ)
  have hF : (((X : ℤ⟦X⟧) - 1) * (X ^ 2 + X - 1)) * F = X ^ 2 := by
    rw [show (((X : ℤ⟦X⟧) - 1) * (X ^ 2 + X - 1)) * F = X ^ 3 * F - C 2 * (X * F) + F by
      rw [map_ofNat]; ring]; ext m
    rw [map_add, map_sub, coeff_X_pow_mul']
    rcases m with _ | _ | _ | m
    · simp [F, show Nat.fib 1 = 1 by decide]
    · simp [F, coeff_succ_X_mul, show Nat.fib 1 = 1 by decide, show Nat.fib 2 = 1 by decide]
    · simp [F, coeff_succ_X_mul, show Nat.fib 2 = 1 by decide, show Nat.fib 3 = 2 by decide]
    · rw [ite_eq_left (by omega), coeff_C_mul, coeff_succ_X_mul]
      simp only [F, coeff_mk, coeff_X_pow, show m + 1 + 1 + 1 ≠ 2 by omega, ↓reduceIte]
      rw [show m + 1 + 1 + 1 - 3 + 1 = m + 1 by omega, show m + 1 + 1 + 1 = m + 3 by omega,
        show m + 2 + 1 = m + 3 by omega, show m + 3 + 1 = m + 4 by omega]
      have h1 := one_le_fib_succ m; have h2 := one_le_fib_succ (m + 2)
      have h3 := one_le_fib_succ (m + 3)
      have hf1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      have hf2 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two; omega
  have hcZ : coeff n (dyckConstrainedFiberSeries ℤ [.up, .up, .down] 2) =
      (Nat.fib (n + 1) - 1 : ℕ) := by
    rw [eq_of_unit_mul_eq (isUnit_uud_denom ℤ) (mul_dyckConstrainedFiberSeries_uud_two ℤ) hF]
    simp [F]
  exact coeff_dyck_fiber_eq_of_int hcZ

/-- Fibonacci formula for `A_2(X)` of `π = [.up, .up]` ($UU$):
`[X^n] A_2(X) = Nat.fib (n + 1) - 1` (OEIS `A000071`). -/
theorem coeff_dyckConstrainedFiberSeries_uu_two_eq_fib_sub_one (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedFiberSeries R [.up, .up] 2) = ((Nat.fib (n + 1) - 1 : ℕ) : R) := by
  have hcZ : coeff n (dyckConstrainedFiberSeries ℤ [.up, .up] 2) = (Nat.fib (n + 1) - 1 : ℕ) := by
    rw [dyckConstrainedFiberSeries_uu_eq_uud ℤ]
    exact coeff_dyckConstrainedFiberSeries_uud_two_eq_fib_sub_one ℤ n
  exact coeff_dyck_fiber_eq_of_int hcZ

/-- Shifted Fibonacci formula for `A_2(X)` of `π = [.up, .up]` ($UU$):
`[X^{n+1}] A_2(X) = Nat.fib (n + 2) - 1`. -/
theorem coeff_succ_dyckConstrainedFiberSeries_uu_two_eq_fib_sub_one
    (R : Type*) [Semiring R] (n : ℕ) :
    coeff (n + 1) (dyckConstrainedFiberSeries R [.up, .up] 2) =
      ((Nat.fib (n + 2) - 1 : ℕ) : R) :=
  coeff_dyckConstrainedFiberSeries_uu_two_eq_fib_sub_one R (n + 1)

/-! ### OEIS `A004148` (generalized Catalan) for `UU`-constrained Dyck paths avoiding `UDU` -/

/-- The class of Dyck paths in $\mathcal{D}^{h_{UU}, \ge}$ avoiding the factor `[.up, .down, .up]`
($UDU$), graded by semilength. -/
abbrev DyckUUAvoidingUDUPath : Type :=
  {P : SkewMotzkinPath // P.IsDyck ∧ IsPatternHeightConstrained [.up, .up] P ∧
    ¬ [.up, .down, .up] <:+: P.toList}

/-- Every fixed-semilength fiber of `DyckUUAvoidingUDUPath` is finite. -/
theorem finite_dyckUUAvoidingUDUPath (n : ℕ) :
    {P : DyckUUAvoidingUDUPath | P.1.semilength = n}.Finite := by
  refine ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).preimage
    Subtype.val_injective.injOn).subset fun P hP ↦ ?_
  exact ⟨P.2.1.isSkewDyck, hP⟩

/-- Ordinary generating series for `UDU`-avoiding paths in $\mathcal{D}^{h_{UU}, \ge}$. -/
noncomputable def dyckUUAvoidingUDUSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  classSeries R (fun P : DyckUUAvoidingUDUPath ↦ P.1.semilength) finite_dyckUUAvoidingUDUPath

/-- Height-`k` fiber series for `UDU`-avoiding paths in $\mathcal{D}^{h_{UU}, \ge}$. -/
noncomputable def dyckUUAvoidingUDUFiberSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  statFiberSeries R (fun P : DyckUUAvoidingUDUPath ↦ P.1.semilength)
    finite_dyckUUAvoidingUDUPath (fun P ↦ P.1.patternHeight [.up, .up]) k

private lemma coeff_dyckUUAvoidingUDUFiberSeries (R : Type*) [Semiring R] (k n : ℕ) :
    coeff n (dyckUUAvoidingUDUFiberSeries R k) =
      ((((finite_dyckUUAvoidingUDUPath n).toFinset).filter
        fun P ↦ P.1.patternHeight [.up, .up] = k).card : R) :=
  coeff_statFiberSeries R _ _ _ k n

private lemma dyck_last_step_eq_down : ∀ {α : SkewMotzkinPath}, α.IsDyck → α ≠ 0 →
    ∃ u, α.toList = u ++ [.down] :=
  fun {α} ↦ SkewMotzkinPath.firstReturnInduction
    (motive := fun α ↦ α.IsDyck → α ≠ 0 → ∃ u, α.toList = u ++ [.down]) (fun _ h ↦ absurd rfl h)
    (fun γ _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_flatCons_iff γ).mp h) id)
    (fun α₁ α₂ _ ih₂ hd _ ↦ by
      rcases (SkewMotzkinPath.isDyck_archUD α₁ α₂).mp hd with ⟨_, h₂⟩
      by_cases hα₂ : α₂ = 0
      · subst hα₂; exact ⟨.up :: α₁.toList, by simp⟩
      · rcases ih₂ h₂ hα₂ with ⟨u, hu⟩; exact ⟨.up :: α₁.toList ++ .down :: u, by simp [hu]⟩)
    (fun α₁ hne _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_archUL_iff α₁ hne).mp h) id)
    (fun α₁ hne γ _ _ h _ ↦ absurd ((SkewMotzkinPath.isDyck_archULF_iff α₁ hne γ).mp h) id) α

private lemma udu_infix_archUD_of_ne_zero {α β : SkewMotzkinPath} (hαd : α.IsDyck) (hα : α ≠ 0) :
    [.up, .down, .up] <:+: (SkewMotzkinPath.archUD α β).toList ↔
      [.up, .down, .up] <:+: α.toList ∨ [.up, .down, .up] <:+: β.toList := by
  rcases dyck_toList_cons_up hαd hα with ⟨w₁, hw₁⟩
  rcases dyck_last_step_eq_down hαd hα with ⟨w₂, hw₂⟩
  constructor
  · rintro ⟨u, v, heq⟩; rw [SkewMotzkinPath.toList_archUD] at heq
    cases u with
    | nil => rw [hw₁] at heq; simp at heq
    | cons _ u' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1 : (u' ++ [.up, .down, .up]) ++ v = α.toList ++ (.down :: β.toList) := by
        simpa [List.append_assoc] using heq.2
      rcases List.append_eq_append_iff.mp h1 with ⟨t, hαt, _⟩ | ⟨t, hu', hδ⟩
      · exact Or.inl ⟨u', t, hαt.symm⟩
      · rcases List.append_eq_append_iff.mp hu' with ⟨r, hαr, hr⟩ | ⟨r, _, ht⟩
        · cases r with
          | nil =>
            simp only [List.nil_append] at hr; subst hr
            simp only [List.cons_append, List.cons.injEq] at hδ; cases hδ.1
          | cons _ r' =>
            simp only [List.cons_append, List.cons.injEq] at hr
            rcases hr with ⟨rfl, hr2⟩
            cases t with
            | nil =>
              simp only [List.append_nil] at hr2
              exact Or.inl ⟨u', [], by simpa [← hr2] using hαr.symm⟩
            | cons _ _ =>
              simp only [List.cons_append, List.cons.injEq] at hδ
              rcases hδ with ⟨rfl, _⟩
              cases r' with
              | nil =>
                rw [hw₂] at hαr
                have hl := congrArg List.getLast? hαr
                simp at hl
              | cons _ r'' =>
                cases r'' <;> simp at hr2
        · subst ht; cases r with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hδ; cases hδ.1
          | cons _ r' =>
            simp only [List.cons_append, List.cons.injEq] at hδ
            exact Or.inr ⟨r', v, hδ.2.symm⟩
  · rintro (⟨u, v, heq⟩ | ⟨u, v, heq⟩)
    · exact List.IsInfix.trans ⟨u, v, heq⟩ ⟨[.up], .down :: β.toList, by simp⟩
    · exact ⟨.up :: (α.toList ++ .down :: u), v, by simp [← heq]⟩

private lemma isPatternHeightConstrained_uu_archUD_zero_zero :
    IsPatternHeightConstrained [.up, .up] (SkewMotzkinPath.archUD 0 0) := by
  simp [isPatternHeightConstrained_archUD, isPatternHeightConstrained_zero]

private lemma patternHeight_uu_archUD_zero_zero :
    (SkewMotzkinPath.archUD 0 0).patternHeight [.up, .up] = 0 :=
  SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (by decide)

/-- Height-`0` fiber series for `UDU`-avoiding paths in $\mathcal{D}^{h_{UU}, \ge}$ equals `1 + X`
(only `0` and `UD` avoid both `UU` and `UDU`). -/
theorem dyckUUAvoidingUDUFiberSeries_zero (R : Type*) [CommRing R] :
    dyckUUAvoidingUDUFiberSeries R 0 = 1 + X := by
  have hr : 1 ≤ patternAmplitude [.up, .up] := by rw [patternAmplitude_uu]; omega
  ext n; rw [coeff_dyckUUAvoidingUDUFiberSeries, map_add, coeff_one, coeff_X]
  have hchar : ∀ Q : DyckUUAvoidingUDUPath, Q.1.patternHeight [.up, .up] = 0 →
      Q.1 = 0 ∨ Q.1 = SkewMotzkinPath.archUD 0 0 := fun Q h0 ↦ by
    have hno := (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr).mp h0
    have hpow := eq_udPow_of_dyck_not_uu Q.2.1 rfl hno
    rcases hQs : Q.1.semilength with _ | _ | k
    · rw [hQs, udPow_zero] at hpow; exact Or.inl hpow
    · rw [hQs, udPow_succ, udPow_zero] at hpow; exact Or.inr hpow
    · exfalso; apply Q.2.2.2; rw [hpow, hQs, udPow_succ, udPow_succ]
      exact ⟨[], .down :: (udPow k).toList, by simp⟩
  cases n with
  | zero =>
    simp only [↓reduceIte, zero_ne_one, add_zero]
    rw [card_finset_filter_eq_one _ (fun Q ↦ Q.1.semilength) 0 (fun _ ↦ by simp) _
      ⟨0, SkewMotzkinPath.isDyck_zero, isPatternHeightConstrained_zero _, by decide⟩ rfl
      (SkewMotzkinPath.patternHeight_zero _) (fun Q hs _ ↦
        (SkewMotzkinPath.length_eq_zero_iff Q.1).mp
          (by rw [← Q.2.1.isSkewDyck.two_mul_semilength_eq_length, hs])), Nat.cast_one]
  | succ m =>
    cases m with
    | zero =>
      simp only [one_ne_zero, ↓reduceIte, zero_add]
      have hU : SkewMotzkinPath.IsDyck (SkewMotzkinPath.archUD 0 0) ∧
          IsPatternHeightConstrained [.up, .up] (SkewMotzkinPath.archUD 0 0) ∧
          ¬ [.up, .down, .up] <:+: (SkewMotzkinPath.archUD 0 0).toList :=
        ⟨by decide, isPatternHeightConstrained_uu_archUD_zero_zero, by decide⟩
      rw [card_finset_filter_eq_one _ (fun Q ↦ Q.1.semilength) 1 (fun _ ↦ by simp) _
        ⟨SkewMotzkinPath.archUD 0 0, hU⟩ (by simp) patternHeight_uu_archUD_zero_zero
        (fun Q hs h0 ↦ by rcases hchar Q h0 with h | h <;> rw [h] at hs <;> simp_all),
        Nat.cast_one]
    | succ k =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, show k + 1 + 1 ≠ 1 by omega, add_zero]
      rw [Finset.filter_eq_empty_iff.mpr fun Q hQ h0 ↦ by
        have hs : Q.1.semilength = k + 2 := by simpa using hQ
        rcases hchar Q h0 with h | h <;> rw [h] at hs <;> simp at hs,
        Finset.card_empty, Nat.cast_zero]

/-- Vanishing of height-`1` paths in `DyckUUAvoidingUDUPath`. -/
@[simp, grind =]
theorem dyckUUAvoidingUDUFiberSeries_one (R : Type*) [Semiring R] :
    dyckUUAvoidingUDUFiberSeries R 1 = 0 := by
  ext n; rw [coeff_dyckUUAvoidingUDUFiberSeries, map_zero]
  rw [Finset.filter_eq_empty_iff.mpr fun Q _ h1 ↦ by
    have hne := SkewMotzkinPath.patternHeight_ne_of_lt_patternAmplitude (P := Q.1) (π := [.up, .up])
      (k := 1) (by decide) (by rw [patternAmplitude_uu]; omega)
    exact hne h1, Finset.card_empty, Nat.cast_zero]

private lemma dyckUUAvoidingUDU_archUD_series_of_iff {R : Type*} [Semiring R]
    (P₀ PA PB : SkewMotzkinPath → Prop) [DecidablePred fun P : DyckUUAvoidingUDUPath ↦ P₀ P.1]
    [DecidablePred fun α : DyckUUAvoidingUDUPath ↦ PA α.1]
    [DecidablePred fun β : DyckUUAvoidingUDUPath ↦ PB β.1]
    (hiff : ∀ P : SkewMotzkinPath, P.IsDyck → (IsPatternHeightConstrained [.up, .up] P ∧
      ¬ [.up, .down, .up] <:+: P.toList ∧ P₀ P ↔
      ∃ α β, α.IsDyck ∧ β.IsDyck ∧ IsPatternHeightConstrained [.up, .up] α ∧
        ¬ [.up, .down, .up] <:+: α.toList ∧ PA α ∧
        IsPatternHeightConstrained [.up, .up] β ∧ ¬ [.up, .down, .up] <:+: β.toList ∧
        PB β ∧ P = SkewMotzkinPath.archUD α β)) {s f g : R⟦X⟧}
    (hs : ∀ n, coeff n s = ((((finite_dyckUUAvoidingUDUPath n).toFinset).filter
      fun P ↦ P₀ P.1).card : R))
    (hf : ∀ i, coeff i f = ((((finite_dyckUUAvoidingUDUPath i).toFinset).filter
      fun α ↦ PA α.1).card : R))
    (hg : ∀ j, coeff j g = ((((finite_dyckUUAvoidingUDUPath j).toFinset).filter
      fun β ↦ PB β.1).card : R)) : s = X * f * g :=
  pow_one (X : R⟦X⟧) ▸ archUD_series_eq (fun n ↦ (finite_dyckUUAvoidingUDUPath n).toFinset)
    (fun P ↦ P.1.semilength) 1 (fun _ _ ↦ by simp) (fun P ↦ P₀ P.1) (fun α ↦ PA α.1)
    (fun β ↦ PB β.1)
    (fun α β hα hβ ↦ let h := (hiff _ ((SkewMotzkinPath.isDyck_archUD _ _).mpr
      ⟨α.2.1, β.2.1⟩)).mpr ⟨α.1, β.1, α.2.1, β.2.1, α.2.2.1, α.2.2.2, hα, β.2.2.1, β.2.2.2, hβ, rfl⟩
      ⟨⟨(SkewMotzkinPath.isDyck_archUD _ _).mpr ⟨α.2.1, β.2.1⟩, h.1, h.2.1⟩, by simp, h.2.2⟩)
    (fun P hP ↦ let ⟨α, β, ha, hb, hac, hano, haP, hbc, hbno, hbP, heq⟩ :=
      (hiff P.1 P.2.1).mp ⟨P.2.2.1, P.2.2.2, hP⟩
      ⟨⟨α, ha, hac, hano⟩, ⟨β, hb, hbc, hbno⟩, haP, hbP, heq⟩) hs hf hg

private lemma coeff_dyckUUAvoidingUDU_partial (R : Type*) [Semiring R] (k j : ℕ) :
    coeff j (partialSeriesSum (dyckUUAvoidingUDUFiberSeries R) k) =
      ((((finite_dyckUUAvoidingUDUPath j).toFinset).filter
        fun β ↦ β.1.patternHeight [.up, .up] ≤ k).card : R) := by
  rw [funext fun i ↦ show dyckUUAvoidingUDUFiberSeries R i =
      statFiberSeries R (fun P : DyckUUAvoidingUDUPath ↦ P.1.semilength)
        finite_dyckUUAvoidingUDUPath (fun P ↦ P.1.patternHeight [.up, .up]) i from rfl,
    coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-- Cleared polynomial equation `(1 - X) * F_2(X) = X ^ 2` for `dyckUUAvoidingUDUFiberSeries`. -/
theorem mul_dyckUUAvoidingUDUFiberSeries_two (R : Type*) [CommRing R] :
    (1 - X) * dyckUUAvoidingUDUFiberSeries R 2 = X ^ 2 := by
  classical
  have hr2 : patternAmplitude [.up, .up] = 2 := patternAmplitude_uu
  have hfe : dyckUUAvoidingUDUFiberSeries R 2 = X ^ 2 *
      (dyckUUAvoidingUDUFiberSeries R 0 + dyckUUAvoidingUDUFiberSeries R 1 +
        dyckUUAvoidingUDUFiberSeries R 2) := by
    rw [show dyckUUAvoidingUDUFiberSeries R 0 + dyckUUAvoidingUDUFiberSeries R 1 +
        dyckUUAvoidingUDUFiberSeries R 2 = partialSeriesSum (dyckUUAvoidingUDUFiberSeries R) 2 by
      rw [partialSeriesSum_succ, partialSeriesSum_succ, partialSeriesSum_zero]]
    have h1 : dyckUUAvoidingUDUFiberSeries R 2 =
        X * (X : R⟦X⟧) * partialSeriesSum (dyckUUAvoidingUDUFiberSeries R) 2 := by
      refine dyckUUAvoidingUDU_archUD_series_of_iff (fun P ↦ P.patternHeight [.up, .up] = 2)
        (fun α ↦ α = SkewMotzkinPath.archUD 0 0)
        (fun β ↦ β.patternHeight [.up, .up] ≤ 2) (fun P hP ↦ ?_)
        (coeff_dyckUUAvoidingUDUFiberSeries R 2) (fun i ↦ ?_) (coeff_dyckUUAvoidingUDU_partial R 2)
      · constructor
        · rintro ⟨hcon, hudu, hh⟩
          rcases (dyck_amp_two_height_two_iff hr2
            (fun hαd hne ↦ let ⟨w, hw⟩ := dyck_toList_cons_up hαd hne
              ⟨[], w ++ [.down], by simp [hw]⟩)
            (up_up_cons_infix_archUD_zero_iff []) hP).mp ⟨hcon, hh⟩ with
            ⟨α, β, hαd, hβd, hαne, hαno, hβc, hβle, rfl⟩
          have hudu' := not_or.mp ((udu_infix_archUD_of_ne_zero hαd hαne).not.mp hudu)
          have hαeq : α = SkewMotzkinPath.archUD 0 0 := by
            have hpow := eq_udPow_of_dyck_not_uu hαd rfl hαno
            rcases hαs : α.semilength with _ | _ | k
            · exact absurd ((SkewMotzkinPath.length_eq_zero_iff α).mp
                (by rw [← hαd.isSkewDyck.two_mul_semilength_eq_length, hαs])) hαne
            · rw [hpow, hαs, udPow_succ, udPow_zero]
            · exfalso; apply hudu'.1; rw [hpow, hαs, udPow_succ, udPow_succ]
              exact ⟨[], .down :: (udPow k).toList, by simp⟩
          subst hαeq
          exact ⟨SkewMotzkinPath.archUD 0 0, β, by decide, hβd,
            isPatternHeightConstrained_uu_archUD_zero_zero, by decide, rfl,
            hβc, hudu'.2, hβle, rfl⟩
        · rintro ⟨α, β, _, hβd, _, _, rfl, hβc, hβudu, hβle, rfl⟩
          have hudu : ¬ [.up, .down, .up] <:+:
              (SkewMotzkinPath.archUD (SkewMotzkinPath.archUD 0 0) β).toList := by
            rw [udu_infix_archUD_of_ne_zero (by decide) (SkewMotzkinPath.archUD_ne_zero 0 0)]
            exact not_or.mpr ⟨by decide, hβudu⟩
          have h2 := (dyck_amp_two_height_two_iff hr2
            (fun hαd hne ↦ let ⟨w, hw⟩ := dyck_toList_cons_up hαd hne
              ⟨[], w ++ [.down], by simp [hw]⟩)
            (up_up_cons_infix_archUD_zero_iff []) hP).mpr
            ⟨SkewMotzkinPath.archUD 0 0, β, by decide, hβd,
              SkewMotzkinPath.archUD_ne_zero 0 0, by decide, hβc, hβle, rfl⟩
          exact ⟨h2.1, hudu, h2.2⟩
      · rw [coeff_X]; cases i with
        | zero =>
          rw [ite_eq_right (by omega), Finset.filter_eq_empty_iff.mpr fun Q hQ heq ↦ by
            have hs : Q.1.semilength = 0 := by simpa using hQ
            rw [heq] at hs; simp at hs, Finset.card_empty, Nat.cast_zero]
        | succ m =>
          cases m with
          | zero =>
            rw [ite_eq_left rfl]
            have hU : SkewMotzkinPath.IsDyck (SkewMotzkinPath.archUD 0 0) ∧
                IsPatternHeightConstrained [.up, .up] (SkewMotzkinPath.archUD 0 0) ∧
                ¬ [.up, .down, .up] <:+: (SkewMotzkinPath.archUD 0 0).toList :=
              ⟨by decide, isPatternHeightConstrained_uu_archUD_zero_zero, by decide⟩
            rw [card_finset_filter_eq_one ((finite_dyckUUAvoidingUDUPath 1).toFinset)
              (fun Q ↦ Q.1.semilength) 1 (fun _ ↦ by simp)
              (fun α : DyckUUAvoidingUDUPath ↦ α.1 = SkewMotzkinPath.archUD 0 0)
              ⟨SkewMotzkinPath.archUD 0 0, hU⟩ (by simp) rfl (fun _ _ h ↦ h), Nat.cast_one]
          | succ k =>
            rw [ite_eq_right (by omega), Finset.filter_eq_empty_iff.mpr fun Q hQ heq ↦ by
              have hs : Q.1.semilength = k + 2 := by simpa using hQ
              rw [heq] at hs; simp at hs, Finset.card_empty, Nat.cast_zero]
    rw [h1, sq]
  rw [dyckUUAvoidingUDUFiberSeries_zero, dyckUUAvoidingUDUFiberSeries_one, add_zero] at hfe
  have hmul : (1 + X) * ((1 - X) * dyckUUAvoidingUDUFiberSeries R 2) = (1 + X) * X ^ 2 := by
    linear_combination hfe
  exact (isUnit_one_add_X R).mul_left_cancel hmul

/-- Anchored Möbius recurrence (`r = 2, p = X, q = 0`) for `dyckUUAvoidingUDUFiberSeries`. -/
theorem isAnchoredMobiusRecurrence_dyckUUAvoidingUDUFiberSeries (R : Type*) [Semiring R] :
    IsAnchoredMobiusRecurrence 2 X 0 (dyckUUAvoidingUDUFiberSeries R) := by
  intro k hk
  have hk3 : 3 ≤ k := hk
  ext n
  rw [zero_add, coeff_X_mul_conv, coeff_dyckUUAvoidingUDUFiberSeries]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte]
    rw [Finset.filter_eq_empty_iff.mpr fun P hP hPk ↦ by
      have hs : P.1.semilength = 0 := by simpa using hP
      have hP0 : P.1 = 0 := (SkewMotzkinPath.length_eq_zero_iff P.1).mp
        (by rw [← P.2.1.isSkewDyck.two_mul_semilength_eq_length, hs])
      rw [hP0, SkewMotzkinPath.patternHeight_zero] at hPk; omega, Finset.card_empty, Nat.cast_zero]
  · simp only [hn, ↓reduceIte]; classical
    let F := fun m ↦ (finite_dyckUUAvoidingUDUPath m).toFinset
    let A := fun i ↦ (F i).filter fun α ↦ α.1.patternHeight [.up, .up] = k - 1
    let B := fun j ↦ (F j).filter fun β ↦ β.1.patternHeight [.up, .up] ≤ k
    let T := (Finset.antidiagonal (n - 1)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
    let S := (F n).filter fun P ↦ P.1.patternHeight [.up, .up] = k
    have hα_ne_zero : ∀ α : SkewMotzkinPath, α.patternHeight [.up, .up] = k - 1 → α ≠ 0 := by
      intro α hα rfl; rw [SkewMotzkinPath.patternHeight_zero] at hα; omega
    have hmem_T : ∀ {ab : ℕ × ℕ} {α β : DyckUUAvoidingUDUPath},
        ⟨ab, (α, β)⟩ ∈ T →
        (SkewMotzkinPath.archUD α.1 β.1).IsDyck ∧
        IsPatternHeightConstrained [.up, .up] (SkewMotzkinPath.archUD α.1 β.1) ∧
        ¬ [.up, .down, .up] <:+: (SkewMotzkinPath.archUD α.1 β.1).toList := fun {ab α β} hx ↦ by
      simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        Finset.mem_filter] at hx
      have hαne := hα_ne_zero α.1 hx.2.1.2
      have hiff := SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff (α := α.1) (β := β.1)
        (π := [.up, .up]) (k := k) (by rw [patternAmplitude_uu]; omega)
      have hc := (hiff.mpr ⟨hx.2.1.2, hx.2.2.2⟩).2
      refine ⟨(SkewMotzkinPath.isDyck_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
        (isPatternHeightConstrained_archUD [.up, .up] α.1 β.1).mpr ⟨hc, α.2.2.1, β.2.2.1⟩, ?_⟩
      rw [udu_infix_archUD_of_ne_zero α.2.1 hαne]
      exact not_or.mpr ⟨α.2.2.2, β.2.2.2⟩
    have hcard : S.card = T.card := (Finset.card_bij (s := T) (t := S)
      (fun ⟨_, ⟨α, β⟩⟩ hx ↦ ⟨SkewMotzkinPath.archUD α.1 β.1, hmem_T hx⟩)
      (fun ⟨ab, ⟨α, β⟩⟩ hx ↦ by
        simp only [T, A, B, F, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
        rcases hx with ⟨hab, ⟨hαs, hαh⟩, ⟨hβs, hβh⟩⟩
        have hiff := SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff (α := α.1) (β := β.1)
          (π := [.up, .up]) (k := k) (by rw [patternAmplitude_uu]; omega)
        simp only [S, F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          SkewMotzkinPath.semilength_archUD]
        exact ⟨by omega, (hiff.mpr ⟨hαh, hβh⟩).1⟩)
      (fun ⟨ab₁, ⟨α₁, β₁⟩⟩ hx₁ ⟨ab₂, ⟨α₂, β₂⟩⟩ hx₂ heq ↦ by
        simp only [T, A, B, F, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
        rcases archUD_eq_archUD_iff.mp (congrArg Subtype.val heq) with ⟨hα, hβ⟩
        have h1 : α₁ = α₂ := Subtype.ext hα; have h2 : β₁ = β₂ := Subtype.ext hβ
        subst h1 h2
        have hab : ab₁ = ab₂ := Prod.ext (hx₁.2.1.1.symm.trans hx₂.2.1.1)
          (hx₁.2.2.1.symm.trans hx₂.2.2.1)
        subst hab; rfl)
      (fun P hP ↦ by
        rcases Finset.mem_filter.mp hP with ⟨hPs, hPh⟩
        have hPsemi : P.1.semilength = n := by simpa [F] using hPs
        rcases (SkewMotzkinPath.isDyck_iff_firstReturn P.1).mp P.2.1 with
          hP0 | ⟨α, β, hαd, hβd, heq⟩
        · rw [hP0, SkewMotzkinPath.patternHeight_zero] at hPh; omega
        · have hcon := P.2.2.1; have hudu := P.2.2.2
          rw [heq, isPatternHeightConstrained_archUD] at hcon
          rcases hcon with ⟨hβle, hαc, hβc⟩
          have hiff := SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff (α := α) (β := β)
            (π := [.up, .up]) (k := k) (by rw [patternAmplitude_uu]; omega)
          rcases hiff.mp ⟨heq ▸ hPh, hβle⟩ with ⟨hαh, hβh⟩
          have hαne := hα_ne_zero α hαh
          rw [heq, udu_infix_archUD_of_ne_zero hαd hαne] at hudu
          rcases not_or.mp hudu with ⟨hαu, hβu⟩
          have hsemi : α.semilength + β.semilength = n - 1 := by
            have := congrArg SkewMotzkinPath.semilength heq; simp at this; omega
          refine ⟨⟨(α.semilength, β.semilength), (⟨α, hαd, hαc, hαu⟩, ⟨β, hβd, hβc, hβu⟩)⟩,
            ?_, Subtype.ext heq.symm⟩
          simp only [T, A, B, F, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
            Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hsemi, ⟨trivial, hαh⟩, ⟨trivial, hβh⟩⟩)).symm
    rw [hcard, ← sum_antidiagonal_card_set (n - 1) A B, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Nat.cast_mul, coeff_dyckUUAvoidingUDUFiberSeries, coeff_dyckUUAvoidingUDU_partial]

/-- Generalized Catalan / peak-less Motzkin quadratic equation (OEIS `A004148`) for
`dyckUUAvoidingUDUSeries R`: `X ^ 2 * G ^ 2 + (X - X ^ 2 - 1) * G + 1 = 0`. -/
theorem dyckUUAvoidingUDUSeries_quadratic (R : Type*) [CommRing R] :
    X ^ 2 * (dyckUUAvoidingUDUSeries R) ^ 2 +
      (X - X ^ 2 - 1) * dyckUUAvoidingUDUSeries R + 1 = 0 := by
  have hconv : ∀ n, ∃ K, ∀ k ≥ K, coeff n (partialSeriesSum (dyckUUAvoidingUDUFiberSeries R) k) =
      coeff n (dyckUUAvoidingUDUSeries R) := fun n ↦ by
    obtain ⟨K, hK⟩ := exists_coeff_statFiberSeries_eq_zero_and_partialSeriesSum_eq R
      (fun P : DyckUUAvoidingUDUPath ↦ P.1.semilength) finite_dyckUUAvoidingUDUPath
      (fun P ↦ P.1.patternHeight [.up, .up]) n
    exact ⟨K, fun k hk ↦ (hK k hk).2⟩
  have hq := mobius_quadratic_eq_zero constantCoeff_X
    (isAnchoredMobiusRecurrence_dyckUUAvoidingUDUFiberSeries R) hconv
  rw [show partialSeriesSum (dyckUUAvoidingUDUFiberSeries R) 2 -
      dyckUUAvoidingUDUFiberSeries R 2 = dyckUUAvoidingUDUFiberSeries R 0 by
    rw [partialSeriesSum_succ, partialSeriesSum_succ, partialSeriesSum_zero,
      dyckUUAvoidingUDUFiberSeries_one R]; ring] at hq
  have hc := clear_mobius_quadratic (D := 1 - (X : R⟦X⟧)) (mul_zero _)
    (mul_dyckUUAvoidingUDUFiberSeries_two R)
    (show (1 - (X : R⟦X⟧)) * dyckUUAvoidingUDUFiberSeries R 0 = 1 - X ^ 2 by
      rw [dyckUUAvoidingUDUFiberSeries_zero R]; ring) hq
  exact ((isUnit_one_sub_X R).pow 2).mul_right_eq_zero.mp <| by linear_combination hc

/-- Generalized Catalan recurrence equation `G = 1 + X * G + X ^ 2 * G * (G - 1)` (OEIS `A004148`)
for `dyckUUAvoidingUDUSeries R`. -/
theorem dyckUUAvoidingUDUSeries_functional_eq (R : Type*) [CommRing R] :
    dyckUUAvoidingUDUSeries R = 1 + X * dyckUUAvoidingUDUSeries R +
      X ^ 2 * dyckUUAvoidingUDUSeries R * (dyckUUAvoidingUDUSeries R - 1) := by
  linear_combination -(dyckUUAvoidingUDUSeries_quadratic R)

/-- First 11 coefficients (`0 ≤ n ≤ 10`) of `dyckUUAvoidingUDUSeries ℤ` matching the generalized
Catalan sequence `A004148`: `[1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423]`. -/
theorem coeff_dyckUUAvoidingUDUSeries_values :
    (List.range 11).map (fun n ↦ coeff n (dyckUUAvoidingUDUSeries ℤ)) =
      [1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423] := by
  have hrec := dyckUUAvoidingUDUSeries_functional_eq ℤ
  have hc : ∀ n, coeff n (dyckUUAvoidingUDUSeries ℤ) =
      (if n = 0 then 1 else coeff (n - 1) (dyckUUAvoidingUDUSeries ℤ)) +
      (if n < 2 then 0 else ∑ p ∈ Finset.antidiagonal (n - 2),
        coeff p.1 (dyckUUAvoidingUDUSeries ℤ) *
          (coeff p.2 (dyckUUAvoidingUDUSeries ℤ) - if p.2 = 0 then 1 else 0)) := fun n ↦ by
    have hn := congrArg (coeff n) hrec
    rw [map_add, map_add, coeff_one] at hn
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.zero_lt_two, add_zero] at hn ⊢
      rw [show X ^ 2 * dyckUUAvoidingUDUSeries ℤ * (dyckUUAvoidingUDUSeries ℤ - 1) =
          X * (X * dyckUUAvoidingUDUSeries ℤ * (dyckUUAvoidingUDUSeries ℤ - 1)) by ring,
        coeff_zero_X_mul, coeff_zero_X_mul] at hn
      simpa using hn
    | succ m =>
      rw [coeff_succ_X_mul, coeff_X_sq_mul_conv] at hn
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add] at hn ⊢
      rw [hn]; congr 1
      split_ifs with hlt
      · rfl
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_sub, coeff_one]
  have h0 : coeff 0 (dyckUUAvoidingUDUSeries ℤ) = 1 := by simp [hc 0]
  have h1 : coeff 1 (dyckUUAvoidingUDUSeries ℤ) = 1 := by simp [hc 1, h0]
  have h2 : coeff 2 (dyckUUAvoidingUDUSeries ℤ) = 1 := by simp [hc 2, h1, h0]
  have h3 : coeff 3 (dyckUUAvoidingUDUSeries ℤ) = 2 := by
    rw [hc 3]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2]
  have h4 : coeff 4 (dyckUUAvoidingUDUSeries ℤ) = 4 := by
    rw [hc 4]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3]
  have h5 : coeff 5 (dyckUUAvoidingUDUSeries ℤ) = 8 := by
    rw [hc 5]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3, h4]
  have h6 : coeff 6 (dyckUUAvoidingUDUSeries ℤ) = 17 := by
    rw [hc 6]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3, h4, h5]
  have h7 : coeff 7 (dyckUUAvoidingUDUSeries ℤ) = 37 := by
    rw [hc 7]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3, h4, h5, h6]
  have h8 : coeff 8 (dyckUUAvoidingUDUSeries ℤ) = 82 := by
    rw [hc 8]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3, h4, h5, h6, h7]
  have h9 : coeff 9 (dyckUUAvoidingUDUSeries ℤ) = 185 := by
    rw [hc 9]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have h10 : coeff 10 (dyckUUAvoidingUDUSeries ℤ) = 423 := by
    rw [hc 10]; simp [Finset.Nat.antidiagonal_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

end Papers.arxiv_2110_02831
