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

public import Papers.arxiv_2110_02831.ConstrainedDyckRecurrences

/-!
# First-Return Generating-Series Recurrences for Constrained Motzkin and Skew Motzkin Paths

This module re-exports `ConstrainedDefs` and `ConstrainedDyckRecurrences` (covering the Dyck
recurrence, the Section 1 Motzkin enumeration theorem for height-constrained Dyck paths, and the
skew Dyck recurrence) and proves the Motzkin and skew Motzkin first-return generating-series
recurrences of Section 3 of Jean-Luc Baril and Sergey Kirgizov, *Lattice paths with a first return
decomposition constrained by the maximal height of a pattern* (`arXiv:2110.02831v2`), together with
exact ground-occurrence corrections and counterexamples at `r_π = 0, k = 1`.

## Main declarations

- **Motzkin recurrence and exact `r_π = 0, k = 1` formula**:
  - `isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries`,
    `isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries_of_one_le`:
    for every pattern `π`, `motzkinConstrainedFiberSeries R π` satisfies
    `IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) (X ^ 2) 0`, and hence
    `IsAnchoredMobiusRecurrence (patternAmplitude π) (X ^ 2) 0` whenever `1 ≤ patternAmplitude π`.
  - `motzkinGroundOccSeries`, `motzkinConstrainedFiberSeries_one_eq_of_amplitude_zero`,
    `not_isAnchoredMobiusRecurrence_zero_motzkin_flat`: exact decomposition at
    `r_π = 0, k = 1` separating paths containing `π` at height `0` from `π`-avoiders, and the
    explicit `π = [.flat]` counterexample showing the `r = 0, k = 1` statement requires
    `1 ≤ patternAmplitude π`.
- **Skew Motzkin recurrence and exact `r_π = 0, k = 1` formula**:
  - `isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries`,
    `isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries_of_one_le`:
    for every pattern `π`, `skewMotzkinConstrainedFiberSeries R π` satisfies
    `IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) (X ^ 2)
      (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)`, and hence at anchor `patternAmplitude π`
    whenever `1 ≤ patternAmplitude π`.
  - `skewMotzkinGroundOccSeries`, `skewMotzkinConstrainedFiberSeries_one_eq_of_amplitude_zero`,
    `not_isAnchoredMobiusRecurrence_zero_skewMotzkin_flat`: exact `r_π = 0, k = 1`
    ground-occurrence decomposition and explicit `π = [.flat]` counterexample.

## Source correspondence

- `arXiv:2110.02831v2`:
  - Section 3.1 (Motzkin recurrence, line 463):
    `isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries`,
    `isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries_of_one_le`,
    `motzkinGroundOccSeries`, `motzkinConstrainedFiberSeries_one_eq_of_amplitude_zero`,
    `not_isAnchoredMobiusRecurrence_zero_motzkin_flat`.
  - Section 3.2 (Skew Motzkin recurrence, line 599):
    `isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries`,
    `isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries_of_one_le`,
    `skewMotzkinGroundOccSeries`, `skewMotzkinConstrainedFiberSeries_one_eq_of_amplitude_zero`,
    `not_isAnchoredMobiusRecurrence_zero_skewMotzkin_flat`.

## Formalization Notes

- For Motzkin and skew Motzkin paths with a positive-length pattern `π` of amplitude `r_π = 0`
  (i.e. `π = F^m`, `m ≥ 1`), the `k = 1` recurrence in Section 3.1 and Section 3.2 states
  `A_1(x) = x^2 A_0(x) (A_0(x) + A_1(x))` (respectively `... (A_0(x) + A_1(x) + x A_0(x) + 1)`),
  whereas `P = U α D β` has `h_π(P) = 1` iff `h_π(α) = 0` AND `π` occurs in `α` (since if `α`
  avoids `π`, `U α D` can only contain `π = F^m` at ordinate `0` or not at all). Thus the
  `k ≥ r_π + 1` recurrence holds unconditionally for all `k ≥ max r_π 1 + 1` (and for all
  `k ≥ r_π + 1` when `r_π ≥ 1`), while at `r_π = 0, k = 1` the factor `A_0(x)` is replaced by
  `motzkinGroundOccSeries` / `skewMotzkinGroundOccSeries`, witnessed by the `π = [.flat]`
  counterexamples in degree `2`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

section MotzkinRecurrence

private lemma archUD_sigma_inj {S : SkewMotzkinPath → Prop}
    (ℓ : {P : SkewMotzkinPath // S P} → ℕ)
    {ab₁ ab₂ : ℕ × ℕ} {α₁ β₁ α₂ β₂ : {P : SkewMotzkinPath // S P}}
    (hαs₁ : ℓ α₁ = ab₁.1) (hβs₁ : ℓ β₁ = ab₁.2)
    (hαs₂ : ℓ α₂ = ab₂.1) (hβs₂ : ℓ β₂ = ab₂.2)
    (heq : SkewMotzkinPath.archUD α₁.1 β₁.1 = SkewMotzkinPath.archUD α₂.1 β₂.1) :
    (⟨ab₁, (α₁, β₁)⟩ : Σ _ : ℕ × ℕ, {P // S P} × {P // S P}) = ⟨ab₂, (α₂, β₂)⟩ := by
  have hfr := congrArg SkewMotzkinPath.firstReturnEquiv heq
  simp only [SkewMotzkinPath.firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq,
    Prod.mk.injEq] at hfr
  rcases hfr with ⟨hα, hβ⟩
  have hα_sub : α₁ = α₂ := Subtype.ext hα
  have hβ_sub : β₁ = β₂ := Subtype.ext hβ
  subst hα_sub; subst hβ_sub
  have hab : ab₁ = ab₂ := by
    ext <;> [exact hαs₁.symm.trans hαs₂; exact hβs₁.symm.trans hβs₂]
  subst hab; rfl

private lemma card_motzkinConstrained_eq_conv (π : List SkewMotzkinStep) {k n : ℕ}
    (hk : max (patternAmplitude π + 1) 2 ≤ k) (hn : 2 ≤ n) :
    (((finite_motzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = k).card =
      ∑ ab ∈ Finset.antidiagonal (n - 2),
        (((finite_motzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = k - 1).card *
        (((finite_motzkinConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ k).card := by
  classical
  let A : ℕ → Finset (MotzkinConstrainedPath π) := fun i ↦
    ((finite_motzkinConstrainedPath π i).toFinset).filter fun α ↦ α.1.patternHeight π = k - 1
  let B : ℕ → Finset (MotzkinConstrainedPath π) := fun j ↦
    ((finite_motzkinConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ k
  let T : Finset (Σ ab : ℕ × ℕ, MotzkinConstrainedPath π × MotzkinConstrainedPath π) :=
    (Finset.antidiagonal (n - 2)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
  let S : Finset (MotzkinConstrainedPath π) :=
    ((finite_motzkinConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π = k
  rw [sum_antidiagonal_card_set (n - 2) A B]
  change S.card = T.card
  refine (Finset.card_bij (s := T) (t := S)
    (fun x hx ↦
      let α := x.2.1
      let β := x.2.2
      ⟨SkewMotzkinPath.archUD α.1 β.1, by
        have hx' := Finset.mem_sigma.mp hx
        have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
        have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
        have hβle : β.1.patternHeight π ≤ (SkewMotzkinPath.archUD α.1 0).patternHeight π := by
          rw [(SkewMotzkinPath.patternHeight_archUD_zero_eq_iff hk).mpr hα]
          exact hβ
        exact ⟨(SkewMotzkinPath.isMotzkin_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
          (isPatternHeightConstrained_archUD π α.1 β.1).mpr
            ⟨hβle, α.2.2, β.2.2⟩⟩⟩)
    ?_ ?_ ?_).symm
  · intro x hx
    rcases x with ⟨ab, ⟨α, β⟩⟩
    simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨hab, ⟨hαs, hαh⟩, ⟨hβs, hβle⟩⟩
    have hP : (SkewMotzkinPath.archUD α.1 β.1).patternHeight π = k :=
      ((SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mpr ⟨hαh, hβle⟩).1
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      SkewMotzkinPath.length_archUD]
    exact ⟨by omega, hP⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨ab₁, ⟨α₁, β₁⟩⟩
    rcases x₂ with ⟨ab₂, ⟨α₂, β₂⟩⟩
    simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact archUD_sigma_inj (fun P ↦ P.1.length)
      hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq)
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_len : P.1.length = n := by simpa [S] using hP'.1
    have hP_h : P.1.patternHeight π = k := hP'.2
    rcases (SkewMotzkinPath.isMotzkin_iff_firstReturn P.1).mp P.2.1 with
      h0 | ⟨γ, _, hPeq⟩ | ⟨α, β, hαm, hβm, hPeq⟩
    · rw [h0, SkewMotzkinPath.length_zero] at hP_len
      omega
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := by
        simpa [hPeq] using P.2.2
      have hle := patternHeight_flatCons_le_of_constrained hcon
      rw [← hPeq] at hle
      omega
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := by
        simpa [hPeq] using P.2.2
      rw [isPatternHeightConstrained_archUD] at hcon
      rcases hcon with ⟨hβle_arch, hαc, hβc⟩
      have hPh : (SkewMotzkinPath.archUD α β).patternHeight π = k := by
        simpa [hPeq] using hP_h
      have hsplit := (SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mp
        ⟨hPh, hβle_arch⟩
      have hlen_sum : α.length + β.length + 2 = n := by
        simpa [hPeq] using hP_len
      refine ⟨⟨(α.length, β.length), (⟨α, ⟨hαm, hαc⟩⟩, ⟨β, ⟨hβm, hβc⟩⟩)⟩, ?_, ?_⟩
      · simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
      · exact Subtype.ext hPeq.symm

/-- **Motzkin first-return recurrence** (Section 3.1): for every pattern `π` over any semiring
`R`, `motzkinConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) (X ^ 2) 0`, i.e., for every
`k ≥ max r_π 1 + 1`, `A_k = X ^ 2 * A_{k - 1} * B_k`. -/
theorem isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) :
    IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) (X ^ 2) 0
      (motzkinConstrainedFiberSeries R π) := by
  intro k hk
  have hk2 : max (patternAmplitude π + 1) 2 ≤ k := by omega
  ext n
  rw [zero_add, coeff_X_sq_mul_conv, coeff_motzkinConstrainedFiberSeries]
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte]
    have hempty : ((finite_motzkinConstrainedPath π n).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hlen : P.1.length = n := by simpa using hP
      rcases (SkewMotzkinPath.isMotzkin_iff_firstReturn P.1).mp P.2.1 with
        h0 | ⟨γ, _, hPeq⟩ | ⟨α, β, _, _, hPeq⟩
      · rw [h0, SkewMotzkinPath.patternHeight_zero] at hPk
        omega
      · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := by
          simpa [hPeq] using P.2.2
        have hle := patternHeight_flatCons_le_of_constrained hcon
        rw [← hPeq] at hle
        omega
      · have hP2 : 2 ≤ P.1.length := by
          rw [hPeq, SkewMotzkinPath.length_archUD]
          omega
        omega
    simp [hempty]
  · simp only [hn, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    rw [card_motzkinConstrained_eq_conv π hk2 hn2, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Nat.cast_mul, coeff_motzkinConstrainedFiberSeries]
    congr 1
    have hfn : motzkinConstrainedFiberSeries R π =
        statFiberSeries R (fun P : MotzkinConstrainedPath π ↦ P.1.length)
          (finite_motzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
      funext (motzkinConstrainedFiberSeries_def R π)
    rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-- **Motzkin first-return recurrence for positive-amplitude patterns**: whenever
`1 ≤ patternAmplitude π`, `motzkinConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (patternAmplitude π) (X ^ 2) 0`. -/
theorem isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries_of_one_le (R : Type*)
    [Semiring R] {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    IsAnchoredMobiusRecurrence (patternAmplitude π) (X ^ 2) 0
      (motzkinConstrainedFiberSeries R π) := by
  simpa [max_eq_left hr] using isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries R π

/-- Generating series of constrained Motzkin paths `P ∈ \mathcal{M}^{h_\pi,\ge}` with
`P.patternHeight π = 0` that contain an occurrence of `π` (`π <:+: P.toList`). -/
noncomputable def motzkinGroundOccSeries (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) : R⟦X⟧ :=
  mk fun n ↦
    ((((finite_motzkinConstrainedPath π n).toFinset).filter
      fun P ↦ P.1.patternHeight π = 0 ∧ π <:+: P.1.toList).card : R)

/-- Definitional unfolding of `motzkinGroundOccSeries`. -/
theorem motzkinGroundOccSeries_def (R : Type*) [Semiring R] (π : List SkewMotzkinStep) :
    motzkinGroundOccSeries R π =
      mk fun n ↦
        ((((finite_motzkinConstrainedPath π n).toFinset).filter
          fun P ↦ P.1.patternHeight π = 0 ∧ π <:+: P.1.toList).card : R) := rfl

@[simp, grind =]
theorem coeff_motzkinGroundOccSeries (R : Type*) [Semiring R] (π : List SkewMotzkinStep)
    (n : ℕ) :
    coeff n (motzkinGroundOccSeries R π) =
      ((((finite_motzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = 0 ∧ π <:+: P.1.toList).card : R) :=
  coeff_mk n _

private lemma concat_patternHeight_eq_one_iff_max_of_amplitude_zero {P A B : SkewMotzkinPath}
    (hcat : P.toList = A.toList ++ B.toList) {π : List SkewMotzkinStep}
    (hr : patternAmplitude π = 0) :
    P.patternHeight π = 1 ↔ max (A.patternHeight π) (B.patternHeight π) = 1 := by
  rcases concat_patternHeight_aux hcat π with ⟨hA, hB, hall⟩
  constructor
  · intro heq
    refine le_antisymm (heq ▸ max_le hA hB) ?_
    have hinf : π <:+: P.toList := SkewMotzkinPath.infix_of_one_le_patternHeight (by omega)
    rcases SkewMotzkinPath.exists_mem_occIndices_eq_patternHeight hinf with ⟨i, hi, hval⟩
    rw [heq] at hval
    rcases hall i hi with h | h | h
    · exact (hval ▸ h).trans (le_max_left _ _)
    · exact (hval ▸ h).trans (le_max_right _ _)
    · omega
  · intro hmax
    refine le_antisymm ?_ (hmax ▸ max_le hA hB)
    rw [SkewMotzkinPath.patternHeight_def]
    refine Finset.sup_le fun i hi ↦ ?_
    rcases hall i hi with h | h | h
    · exact h.trans ((le_max_left _ _).trans hmax.le)
    · exact h.trans ((le_max_right _ _).trans hmax.le)
    · omega

private lemma patternHeight_archUD_eq_one_and_le_of_amplitude_zero
    {π : List SkewMotzkinStep} (hr : patternAmplitude π = 0)
    (α β : SkewMotzkinPath) :
    (SkewMotzkinPath.archUD α β).patternHeight π = 1 ∧
        β.patternHeight π ≤ (SkewMotzkinPath.archUD α 0).patternHeight π ↔
      (α.patternHeight π = 0 ∧ π <:+: α.toList) ∧ β.patternHeight π ≤ 1 := by
  have harch0_eq : (SkewMotzkinPath.archUD α 0).patternHeight π =
      if π <:+: α.toList then α.patternHeight π + 1 else 0 := by
    by_cases hinf : π <:+: α.toList
    · rw [ite_eq_left hinf, SkewMotzkinPath.patternHeight_archUD_zero_of_infix hinf]
    · rw [ite_eq_right hinf, SkewMotzkinPath.patternHeight_archUD_zero_of_not_infix hinf, hr]
      simp
  have hcat : (SkewMotzkinPath.archUD α β).toList =
      (SkewMotzkinPath.archUD α 0).toList ++ β.toList := by simp
  rw [concat_patternHeight_eq_one_iff_max_of_amplitude_zero hcat hr, harch0_eq]
  by_cases hinf : π <:+: α.toList
  · rw [ite_eq_left hinf]
    constructor
    · rintro ⟨hm, hle⟩
      rw [max_eq_left hle] at hm
      have hα0 : α.patternHeight π = 0 := by omega
      rw [hα0, zero_add] at hle
      exact ⟨⟨hα0, hinf⟩, hle⟩
    · rintro ⟨⟨hα0, _⟩, hβ1⟩
      rw [hα0, zero_add]
      exact ⟨max_eq_left hβ1, hβ1⟩
  · rw [ite_eq_right hinf]
    constructor
    · rintro ⟨hm, hle⟩
      have hβ0 : β.patternHeight π = 0 := by omega
      rw [hβ0] at hm
      simp at hm
    · rintro ⟨⟨_, hinf'⟩, _⟩
      exact absurd hinf' hinf

private lemma card_motzkinConstrained_one_of_amplitude_zero
    {π : List SkewMotzkinStep} (hr : patternAmplitude π = 0) {n : ℕ} (hn : 2 ≤ n) :
    (((finite_motzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = 1).card =
      ∑ ab ∈ Finset.antidiagonal (n - 2),
        (((finite_motzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = 0 ∧ π <:+: α.1.toList).card *
        (((finite_motzkinConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ 1).card := by
  classical
  let A : ℕ → Finset (MotzkinConstrainedPath π) := fun i ↦
    ((finite_motzkinConstrainedPath π i).toFinset).filter
      fun α ↦ α.1.patternHeight π = 0 ∧ π <:+: α.1.toList
  let B : ℕ → Finset (MotzkinConstrainedPath π) := fun j ↦
    ((finite_motzkinConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ 1
  let T : Finset (Σ ab : ℕ × ℕ, MotzkinConstrainedPath π × MotzkinConstrainedPath π) :=
    (Finset.antidiagonal (n - 2)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
  let S : Finset (MotzkinConstrainedPath π) :=
    ((finite_motzkinConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π = 1
  rw [sum_antidiagonal_card_set (n - 2) A B]
  change S.card = T.card
  refine (Finset.card_bij (s := T) (t := S)
    (fun x hx ↦
      let α := x.2.1
      let β := x.2.2
      ⟨SkewMotzkinPath.archUD α.1 β.1, by
        have hx' := Finset.mem_sigma.mp hx
        have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
        have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
        have hβle : β.1.patternHeight π ≤ (SkewMotzkinPath.archUD α.1 0).patternHeight π := by
          rw [SkewMotzkinPath.patternHeight_archUD_zero_of_infix hα.2, hα.1, zero_add]
          exact hβ
        exact ⟨(SkewMotzkinPath.isMotzkin_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
          (isPatternHeightConstrained_archUD π α.1 β.1).mpr
            ⟨hβle, α.2.2, β.2.2⟩⟩⟩)
    ?_ ?_ ?_).symm
  · intro x hx
    rcases x with ⟨ab, ⟨α, β⟩⟩
    simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨hab, ⟨hαs, hαh⟩, ⟨hβs, hβle⟩⟩
    have hP := ((patternHeight_archUD_eq_one_and_le_of_amplitude_zero hr α.1 β.1).mpr
      ⟨hαh, hβle⟩).1
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      SkewMotzkinPath.length_archUD]
    exact ⟨by omega, hP⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨ab₁, ⟨α₁, β₁⟩⟩
    rcases x₂ with ⟨ab₂, ⟨α₂, β₂⟩⟩
    simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact archUD_sigma_inj (fun P ↦ P.1.length)
      hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq)
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_len : P.1.length = n := by simpa [S] using hP'.1
    have hP_h : P.1.patternHeight π = 1 := hP'.2
    rcases (SkewMotzkinPath.isMotzkin_iff_firstReturn P.1).mp P.2.1 with
      h0 | ⟨γ, _, hPeq⟩ | ⟨α, β, hαm, hβm, hPeq⟩
    · rw [h0, SkewMotzkinPath.length_zero] at hP_len
      omega
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := by
        simpa [hPeq] using P.2.2
      have hle := patternHeight_flatCons_le_of_constrained hcon
      rw [← hPeq, hr] at hle
      omega
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := by
        simpa [hPeq] using P.2.2
      rw [isPatternHeightConstrained_archUD] at hcon
      rcases hcon with ⟨hβle_arch, hαc, hβc⟩
      have hPh : (SkewMotzkinPath.archUD α β).patternHeight π = 1 := by
        simpa [hPeq] using hP_h
      have hsplit := (patternHeight_archUD_eq_one_and_le_of_amplitude_zero hr α β).mp
        ⟨hPh, hβle_arch⟩
      have hlen_sum : α.length + β.length + 2 = n := by
        simpa [hPeq] using hP_len
      refine ⟨⟨(α.length, β.length), (⟨α, ⟨hαm, hαc⟩⟩, ⟨β, ⟨hβm, hβc⟩⟩)⟩, ?_, ?_⟩
      · simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
      · exact Subtype.ext hPeq.symm

/-- Exact `r_π = 0, k = 1` Motzkin recurrence when `patternAmplitude π = 0`:
`A_1(X) = X^2 * motzkinGroundOccSeries R π * (A_0(X) + A_1(X))`. -/
theorem motzkinConstrainedFiberSeries_one_eq_of_amplitude_zero (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hr : patternAmplitude π = 0) :
    motzkinConstrainedFiberSeries R π 1 =
      X ^ 2 * motzkinGroundOccSeries R π *
        partialSeriesSum (motzkinConstrainedFiberSeries R π) 1 := by
  ext n
  rw [coeff_X_sq_mul_conv, coeff_motzkinConstrainedFiberSeries]
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte]
    have hempty : ((finite_motzkinConstrainedPath π n).toFinset).filter
        (fun P ↦ P.1.patternHeight π = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hlen : P.1.length = n := by simpa using hP
      rcases (SkewMotzkinPath.isMotzkin_iff_firstReturn P.1).mp P.2.1 with
        h0 | ⟨γ, _, hPeq⟩ | ⟨α, β, _, _, hPeq⟩
      · rw [h0, SkewMotzkinPath.patternHeight_zero] at hPk
        omega
      · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := by
          simpa [hPeq] using P.2.2
        have hle := patternHeight_flatCons_le_of_constrained hcon
        rw [← hPeq, hr] at hle
        omega
      · have hP2 : 2 ≤ P.1.length := by
          rw [hPeq, SkewMotzkinPath.length_archUD]
          omega
        omega
    simp [hempty]
  · simp only [hn, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    rw [card_motzkinConstrained_one_of_amplitude_zero hr hn2, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Nat.cast_mul, coeff_motzkinGroundOccSeries]
    congr 1
    have hfn : motzkinConstrainedFiberSeries R π =
        statFiberSeries R (fun P : MotzkinConstrainedPath π ↦ P.1.length)
          (finite_motzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
      funext (motzkinConstrainedFiberSeries_def R π)
    rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-- Explicit `r_π = 0, k = 1` counterexample for Motzkin paths with `π = [.flat]`: at `k = 1`,
`coeff 2 (motzkinConstrainedFiberSeries ℤ [.flat] 1) = 0`, whereas
`coeff 2 (X ^ 2 * motzkinConstrainedFiberSeries ℤ [.flat] 0 *
  (0 + partialSeriesSum (motzkinConstrainedFiberSeries ℤ [.flat]) 1)) = 1`. -/
theorem not_isAnchoredMobiusRecurrence_zero_motzkin_flat :
    ¬ IsAnchoredMobiusRecurrence 0 (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat]) := by
  intro hrec
  have h1 := congrArg (coeff 2) (hrec 1 (le_refl 1))
  have hlhs : coeff 2 (motzkinConstrainedFiberSeries ℤ [.flat] 1) = 0 := by
    rw [motzkinConstrainedFiberSeries_one_eq_of_amplitude_zero ℤ rfl, coeff_X_sq_mul_conv]
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_motzkinGroundOccSeries]
    have hempty : ((finite_motzkinConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 0 ∧ [.flat] <:+: P.1.toList) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP ⟨_, hinf⟩
      have hlen0 : P.1.length = 0 := by simpa using hP
      have hnil : P.1.toList = [] := List.length_eq_zero_iff.mp hlen0
      rw [hnil] at hinf
      rcases hinf with ⟨u, v, heq⟩
      have hlen := congrArg List.length heq
      simp at hlen
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  have hrhs : coeff 2 (X ^ 2 * motzkinConstrainedFiberSeries ℤ [.flat] 0 *
      (0 + partialSeriesSum (motzkinConstrainedFiberSeries ℤ [.flat]) 1)) = 1 := by
    rw [zero_add, coeff_X_sq_mul_conv]
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_motzkinConstrainedFiberSeries, coeff_partialSeriesSum,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have h0card : ((finite_motzkinConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨0, SkewMotzkinPath.isMotzkin_zero,
        isPatternHeightConstrained_zero [.flat]⟩, ?_⟩
      ext P
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, _⟩
        ext1
        exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
      · rintro rfl
        exact ⟨rfl, SkewMotzkinPath.patternHeight_zero [.flat]⟩
    have h1card : ((finite_motzkinConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hlen0 : P.1.length = 0 := by simpa using hP
      have hP0 : P.1 = 0 := (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen0
      rw [hP0, SkewMotzkinPath.patternHeight_zero] at hPk
      omega
    rw [h0card, h1card]
    norm_num
  rw [hlhs, hrhs] at h1
  norm_num at h1

end MotzkinRecurrence

section SkewMotzkinRecurrence

private lemma not_one_le_length_arch_lt_two {P : SkewMotzkinPath} (hP : P.length < 2)
    (π : List SkewMotzkinStep) (hc : IsPatternHeightConstrained π P) :
    P.patternHeight π = 0 := by
  refine SkewMotzkinPath.firstReturnCases
    (motive := fun Q ↦ Q.length < 2 → IsPatternHeightConstrained π Q → Q.patternHeight π = 0)
    (fun _ _ ↦ SkewMotzkinPath.patternHeight_zero π)
    (fun γ hlen hcon ↦ by
      have hle := patternHeight_flatCons_le_of_constrained hcon
      by_cases hr0 : patternAmplitude π = 0
      · omega
      · rw [isPatternHeightConstrained_flatCons] at hcon
        have hlenγ : γ.length = 0 := by
          rw [SkewMotzkinPath.length_flatCons] at hlen; omega
        have hγ0 : γ = 0 := (SkewMotzkinPath.length_eq_zero_iff γ).mp hlenγ
        rw [hγ0, SkewMotzkinPath.patternHeight_flatCons_zero])
    (fun α β hlen _ ↦ by rw [SkewMotzkinPath.length_archUD] at hlen; omega)
    (fun α hα hlen _ ↦ by rw [SkewMotzkinPath.length_archUL] at hlen; omega)
    (fun α hα γ hlen _ ↦ by rw [SkewMotzkinPath.length_archULF] at hlen; omega)
    P hP hc

private lemma singleArch_patternHeight_aux {P α : SkewMotzkinPath} {s : SkewMotzkinStep}
    (hP : P.toList = .up :: (α.toList ++ [s])) (π : List SkewMotzkinStep) :
    (π <:+: α.toList → P.patternHeight π = α.patternHeight π + 1) ∧
    (¬ π <:+: α.toList →
      P.patternHeight π = if π <:+: P.toList then patternAmplitude π else 0) := by
  have hPlen : P.toList.length = α.toList.length + 2 := by simp [hP]
  have hint_mem : ∀ j ∈ occIndices π α.toList, j + 1 ∈ occIndices π P.toList ∧
      P.occHeight π (j + 1) = α.occHeight π j + 1 := by
    intro j hj
    rcases mem_occIndices.mp hj with ⟨hjlen, hjtake⟩
    have hj1_occ : j + 1 ∈ occIndices π P.toList := by
      rw [mem_occIndices, hPlen]
      refine ⟨by omega, ?_⟩
      rw [hP, List.drop_succ_cons, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega), hjtake]
    refine ⟨hj1_occ, ?_⟩
    have hcP := P.coe_occHeight π (j + 1)
    have hcα := α.coe_occHeight π j
    rw [(mem_occIndices.mp hj1_occ).2] at hcP
    rw [hjtake] at hcα
    have htakeP : P.toList.take (j + 1) = .up :: α.toList.take j := by
      rw [hP, List.take_succ_cons, List.take_append_of_le_length (by omega)]
    have hend1 : (SkewMotzkinStep.endPoint (0, 0) (.up :: α.toList.take j)).2 =
        (SkewMotzkinStep.endPoint (0, 0) (α.toList.take j)).2 + 1 := by
      have hsh := SkewMotzkinStep.endPoint_add (0, 0) (1, 1) (α.toList.take j)
      have hz : ((0 : ℤ), (0 : ℤ)) + (1, 1) = (1, 1) := rfl
      rw [SkewMotzkinStep.endPoint_cons]
      change (SkewMotzkinStep.endPoint (1, 1) (α.toList.take j)).2 = _
      rw [← hz, hsh]; rfl
    rw [htakeP, hend1, SkewMotzkinStep.maxOrdinate_add] at hcP; omega
  have hcases : ∀ i ∈ occIndices π P.toList,
      P.occHeight π i = patternAmplitude π ∨
        (1 ≤ i ∧ i - 1 ∈ occIndices π α.toList ∧ P.occHeight π i = α.occHeight π (i - 1) + 1) := by
    intro i hi
    rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
    rw [hPlen] at hilen
    by_cases hi0 : i = 0
    · subst hi0; left
      refine SkewMotzkinPath.occHeight_eq_patternAmplitude_of_exists_zero hi
        ⟨0, Nat.zero_le _, ?_⟩
      simp [SkewMotzkinStep.getElem_scanPoints_zero]
    · by_cases hiend : i + π.length = α.toList.length + 2
      · left
        refine SkewMotzkinPath.occHeight_eq_patternAmplitude_of_exists_zero hi
          ⟨π.length, le_rfl, ?_⟩
        have heq : i + π.length = P.toList.length := by rw [hPlen]; exact hiend
        have hget : (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + π.length]'(by
            simp [hPlen]; omega) =
            (SkewMotzkinStep.scanPoints (0, 0) P.toList)[P.toList.length]'(by simp) := by
          congr 1
        rw [hget, SkewMotzkinStep.getElem_scanPoints_length]; exact P.endPoint_snd
      · right
        have hi1 : 1 ≤ i := by omega
        set j := i - 1
        have hij : j + 1 = i := by omega
        have hjlen : j + π.length ≤ α.toList.length := by omega
        have hj_occ : j ∈ occIndices π α.toList := by
          rw [mem_occIndices]; refine ⟨hjlen, ?_⟩
          rw [← hij, hP, List.drop_succ_cons, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)] at hitake
          exact hitake
        exact ⟨hi1, hj_occ, hij ▸ (hint_mem j hj_occ).2⟩
  refine ⟨fun hinf ↦ ?_, fun hno ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [SkewMotzkinPath.patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hcases i hi with hbd | ⟨_, hj, heq⟩
      · have hle := SkewMotzkinPath.patternAmplitude_le_patternHeight hinf; omega
      · have hle := SkewMotzkinPath.occHeight_le_patternHeight hj; omega
    · rcases SkewMotzkinPath.exists_mem_occIndices_eq_patternHeight hinf with ⟨j, hj, heq⟩
      rcases hint_mem j hj with ⟨hj1, hval⟩
      have hle := SkewMotzkinPath.occHeight_le_patternHeight hj1; omega
  · split_ifs with hinfP
    · refine le_antisymm ?_ (SkewMotzkinPath.patternAmplitude_le_patternHeight hinfP)
      rw [SkewMotzkinPath.patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hcases i hi with hbd | ⟨_, hj, _⟩
      · omega
      · exact absurd (nonempty_occIndices_iff.mp ⟨_, hj⟩) hno
    · exact SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hinfP

private lemma patternHeight_archUL_eq_one_of_amplitude_zero
    {π : List SkewMotzkinStep} (hr : patternAmplitude π = 0)
    {α : SkewMotzkinPath} (hα : α ≠ 0) :
    (SkewMotzkinPath.archUL α hα).patternHeight π = 1 ↔
      α.patternHeight π = 0 ∧ π <:+: α.toList := by
  rcases singleArch_patternHeight_aux (SkewMotzkinPath.toList_archUL α hα) π with ⟨h1, h2⟩
  by_cases hinf : π <:+: α.toList
  · rw [h1 hinf]
    exact ⟨fun heq ↦ ⟨by omega, hinf⟩, fun ⟨h0, _⟩ ↦ by omega⟩
  · rw [h2 hinf, hr]
    by_cases hinfP : π <:+: (SkewMotzkinPath.archUL α hα).toList
    · rw [ite_eq_left hinfP]
      exact ⟨fun h ↦ absurd h (by omega), fun ⟨_, hi⟩ ↦ absurd hi hinf⟩
    · rw [ite_eq_right hinfP]
      exact ⟨fun h ↦ absurd h (by omega), fun ⟨_, hi⟩ ↦ absurd hi hinf⟩

private lemma patternHeight_flatCons_eq_zero_of_amplitude_zero
    {π : List SkewMotzkinStep} (hr : patternAmplitude π = 0)
    {γ : SkewMotzkinPath} (hγ : γ.patternHeight π = 0) :
    (SkewMotzkinPath.flatCons γ).patternHeight π = 0 := by
  rw [SkewMotzkinPath.patternHeight_def]
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Nat.zero_le _)
  rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
  have hc := (SkewMotzkinPath.flatCons γ).coe_occHeight π i
  rw [hitake] at hc
  by_cases hi0 : i = 0
  · subst hi0
    have hF_end : (SkewMotzkinStep.endPoint (0, 0)
        ((SkewMotzkinPath.flatCons γ).toList.take 0)).2 = 0 := rfl
    have h0max : SkewMotzkinStep.maxOrdinate 0 π = 0 := by
      have := coe_patternAmplitude π
      have hmin := SkewMotzkinStep.minOrdinate_le_self 0 π
      have hmax' := SkewMotzkinStep.self_le_maxOrdinate 0 π
      omega
    rw [hF_end, h0max] at hc
    omega
  · have hpos : 1 ≤ i := by omega
    set j := i - 1
    have hij : j + 1 = i := by omega
    have hj_occ : j ∈ occIndices π γ.toList := by
      rw [mem_occIndices]
      refine ⟨by simp at hilen; omega, ?_⟩
      rw [← hij, SkewMotzkinPath.toList_flatCons, List.drop_succ_cons] at hitake
      exact hitake
    have hγ_le := SkewMotzkinPath.occHeight_le_patternHeight hj_occ
    have hcγ := γ.coe_occHeight π j
    rw [(mem_occIndices.mp hj_occ).2] at hcγ
    have htakeF : (SkewMotzkinPath.flatCons γ).toList.take (j + 1) =
        .flat :: γ.toList.take j := by
      rw [SkewMotzkinPath.toList_flatCons, List.take_succ_cons]
    have hendF : (SkewMotzkinStep.endPoint (0, 0) (.flat :: γ.toList.take j)).2 =
        (SkewMotzkinStep.endPoint (0, 0) (γ.toList.take j)).2 := by
      have hsh := SkewMotzkinStep.endPoint_add (0, 0) (1, 0) (γ.toList.take j)
      have hz : ((0 : ℤ), (0 : ℤ)) + (1, 0) = (1, 0) :=
        Prod.ext (Int.zero_add 1) (Int.zero_add 0)
      rw [SkewMotzkinStep.endPoint_cons]
      change (SkewMotzkinStep.endPoint (1, 0) (γ.toList.take j)).2 = _
      rw [← hz, hsh]
      exact Int.add_zero _
    rw [← hij, htakeF, hendF] at hc
    have hocc_eq : (SkewMotzkinPath.flatCons γ).occHeight π (j + 1) = γ.occHeight π j := by
      omega
    rw [hij] at hocc_eq
    rw [hocc_eq]
    omega

private lemma patternHeight_archULF_eq_one_of_amplitude_zero
    {π : List SkewMotzkinStep} (hr : patternAmplitude π = 0)
    {α : SkewMotzkinPath} (hα : α ≠ 0) {γ : SkewMotzkinPath} (hγ : γ.patternHeight π = 0) :
    (SkewMotzkinPath.archULF α hα γ).patternHeight π = 1 ↔
      α.patternHeight π = 0 ∧ π <:+: α.toList := by
  have hF0 : (SkewMotzkinPath.flatCons γ).patternHeight π = 0 :=
    patternHeight_flatCons_eq_zero_of_amplitude_zero hr hγ
  have hcat : (SkewMotzkinPath.archULF α hα γ).toList =
      (SkewMotzkinPath.archUL α hα).toList ++ (SkewMotzkinPath.flatCons γ).toList := by simp
  rw [concat_patternHeight_eq_one_iff_max_of_amplitude_zero hcat hr, hF0,
    max_eq_left (Nat.zero_le _), patternHeight_archUL_eq_one_of_amplitude_zero hr hα]

private lemma card_skewMotzkinConstrained_eq_conv (π : List SkewMotzkinStep) {k n : ℕ}
    (hk : max (patternAmplitude π + 1) 2 ≤ k) (hn : 2 ≤ n) :
    (((finite_skewMotzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = k).card =
      ∑ ab ∈ Finset.antidiagonal (n - 2),
        (((finite_skewMotzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = k - 1).card *
        (((finite_skewMotzkinConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ k).card +
      (if n = 2 then 0
      else ∑ ab ∈ Finset.antidiagonal (n - 3),
        (((finite_skewMotzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = k - 1).card *
        (((finite_skewMotzkinConstrainedPath π ab.2).toFinset).filter
          fun γ ↦ γ.1.patternHeight π = 0).card) +
      (((finite_skewMotzkinConstrainedPath π (n - 2)).toFinset).filter
        fun α ↦ α.1.patternHeight π = k - 1).card := by
  classical
  let A : ℕ → Finset (SkewMotzkinConstrainedPath π) := fun i ↦
    ((finite_skewMotzkinConstrainedPath π i).toFinset).filter fun α ↦ α.1.patternHeight π = k - 1
  let B : ℕ → Finset (SkewMotzkinConstrainedPath π) := fun j ↦
    ((finite_skewMotzkinConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ k
  let C : ℕ → Finset (SkewMotzkinConstrainedPath π) := fun j ↦
    ((finite_skewMotzkinConstrainedPath π j).toFinset).filter fun γ ↦ γ.1.patternHeight π = 0
  let T₁ : Finset (Σ ab : ℕ × ℕ, SkewMotzkinConstrainedPath π × SkewMotzkinConstrainedPath π) :=
    (Finset.antidiagonal (n - 2)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
  let T₂ : Finset (Σ ab : ℕ × ℕ, SkewMotzkinConstrainedPath π × SkewMotzkinConstrainedPath π) :=
    if n = 2 then ∅ else (Finset.antidiagonal (n - 3)).sigma fun ab ↦ A ab.1 ×ˢ C ab.2
  let T₃ : Finset (SkewMotzkinConstrainedPath π) := A (n - 2)
  let T := Finset.disjSum T₁ (Finset.disjSum T₂ T₃)
  let S : Finset (SkewMotzkinConstrainedPath π) :=
    ((finite_skewMotzkinConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π = k
  have hTcard : T.card =
      ∑ ab ∈ Finset.antidiagonal (n - 2), (A ab.1).card * (B ab.2).card +
      (if n = 2 then 0
        else ∑ ab ∈ Finset.antidiagonal (n - 3), (A ab.1).card * (C ab.2).card) +
      (A (n - 2)).card := by
    rw [Finset.card_disjSum, Finset.card_disjSum, sum_antidiagonal_card_set (n - 2) A B]
    have hT₂ : T₂.card = if n = 2 then 0
        else ∑ ab ∈ Finset.antidiagonal (n - 3), (A ab.1).card * (C ab.2).card := by
      by_cases hn2 : n = 2
      · simp only [T₂, hn2, ↓reduceIte, Finset.card_empty]
      · simp only [T₂, hn2, ↓reduceIte, sum_antidiagonal_card_set (n - 3) A C]
    rw [hT₂, add_assoc]
  rw [← hTcard]
  change S.card = T.card
  refine (Finset.card_bij (s := T) (t := S)
    (fun x hx ↦ match x with
      | Sum.inl ⟨_, ⟨α, β⟩⟩ =>
        ⟨SkewMotzkinPath.archUD α.1 β.1, by
          have hx' := Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp hx)
          have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
          have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
          have hβle : β.1.patternHeight π ≤ (SkewMotzkinPath.archUD α.1 0).patternHeight π := by
            rw [(SkewMotzkinPath.patternHeight_archUD_zero_eq_iff hk).mpr hα]
            exact hβ
          exact (isPatternHeightConstrained_archUD π α.1 β.1).mpr
            ⟨hβle, α.2, β.2⟩⟩
      | Sum.inr (Sum.inl ⟨_, ⟨α, γ⟩⟩) =>
        ⟨SkewMotzkinPath.archULF α.1
          (SkewMotzkinPath.ne_zero_of_patternHeight_eq_sub_one (le_of_max_le_right hk) (by
            have hx' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
            by_cases hn2 : n = 2
            · simp [T₂, hn2] at hx'
            · dsimp only [T₂] at hx'
              rw [ite_eq_right hn2, Finset.mem_sigma] at hx'
              exact (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2))
          γ.1, by
            have hx' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
            have hγ0 : γ.1.patternHeight π = 0 := by
              by_cases hn2 : n = 2
              · simp [T₂, hn2] at hx'
              · dsimp only [T₂] at hx'
                rw [ite_eq_right hn2, Finset.mem_sigma] at hx'
                exact (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
            exact (isPatternHeightConstrained_archULF π α.1 _ γ.1).mpr
              ⟨hγ0, α.2, γ.2⟩⟩
      | Sum.inr (Sum.inr α) =>
        ⟨SkewMotzkinPath.archUL α.1
          (SkewMotzkinPath.ne_zero_of_patternHeight_eq_sub_one (le_of_max_le_right hk)
            (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx))).2),
          (isPatternHeightConstrained_archUL π α.1 _).mpr α.2⟩)
    ?_ ?_ ?_).symm
  · rintro (⟨ab, ⟨α, β⟩⟩ | (⟨ab, ⟨α, γ⟩⟩ | α)) hx
    · simp only [T, T₁, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαl, hαh⟩, ⟨hβl, hβle⟩⟩
      have hP : (SkewMotzkinPath.archUD α.1 β.1).patternHeight π = k :=
        ((SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mpr ⟨hαh, hβle⟩).1
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_archUD]
      exact ⟨by omega, hP⟩
    · have hx' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
      by_cases hn2 : n = 2
      · simp [T₂, hn2] at hx'
      · simp only [T₂, hn2, ↓reduceIte, A, C, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq] at hx'
        rcases hx' with ⟨hab, ⟨hαl, hαh⟩, ⟨hγl, hγ0⟩⟩
        have hαne : α.1 ≠ 0 := SkewMotzkinPath.ne_zero_of_patternHeight_eq_sub_one
          (le_of_max_le_right hk) hαh
        have hP : (SkewMotzkinPath.archULF α.1 hαne γ.1).patternHeight π = k :=
          (SkewMotzkinPath.patternHeight_archULF_eq_iff hαne hγ0 hk).mpr hαh
        simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          SkewMotzkinPath.length_archULF]
        exact ⟨by omega, hP⟩
    · have hx' := Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
      simp only [T₃, A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx'
      rcases hx' with ⟨hαl, hαh⟩
      have hαne : α.1 ≠ 0 := SkewMotzkinPath.ne_zero_of_patternHeight_eq_sub_one
        (le_of_max_le_right hk) hαh
      have hP : (SkewMotzkinPath.archUL α.1 hαne).patternHeight π = k :=
        (SkewMotzkinPath.patternHeight_archUL_eq_iff hαne hk).mpr hαh
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_archUL]
      exact ⟨by omega, hP⟩
  · rintro (⟨ab₁, ⟨α₁, β₁⟩⟩ | (⟨ab₁, ⟨α₁, γ₁⟩⟩ | α₁)) hx₁
      (⟨ab₂, ⟨α₂, β₂⟩⟩ | (⟨ab₂, ⟨α₂, γ₂⟩⟩ | α₂)) hx₂ heq
    · simp only [T, T₁, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg Sum.inl (archUD_sigma_inj (fun P ↦ P.1.length)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hx₁' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx₁)
      have hx₂' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx₂)
      by_cases hn2 : n = 2
      · simp [T₂, hn2] at hx₁'
      · simp only [T₂, hn2, ↓reduceIte, A, C, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq] at hx₁' hx₂'
        have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq)
        simp only [SkewMotzkinPath.firstReturnEquiv_archULF, Sum.inr.injEq, Prod.mk.injEq,
          Subtype.mk.injEq] at hfr
        rcases hfr with ⟨hα, hγ⟩
        have hα_sub : α₁ = α₂ := Subtype.ext hα
        have hγ_sub : γ₁ = γ₂ := Subtype.ext hγ
        have hab : ab₁ = ab₂ := by
          ext <;> [exact hx₁'.2.1.1.symm.trans (hα ▸ hx₂'.2.1.1);
            exact hx₁'.2.2.1.symm.trans (hγ ▸ hx₂'.2.2.1)]
        subst hab; subst hα_sub; subst hγ_sub; rfl
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq)
      simp only [SkewMotzkinPath.firstReturnEquiv_archUL, Sum.inr.injEq, Sum.inl.injEq,
        Subtype.mk.injEq] at hfr
      have hα_sub : α₁ = α₂ := Subtype.ext hfr
      subst hα_sub; rfl
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_len : P.1.length = n := by simpa [S] using hP'.1
    have hP_h : P.1.patternHeight π = k := hP'.2
    rcases hx : SkewMotzkinPath.firstReturnEquiv P.1 with
      u | γ | ⟨α, β⟩ | ⟨α, hαne⟩ | ⟨⟨α, hαne⟩, γ⟩
    · have h0 : P.1 = 0 := SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      rw [h0, SkewMotzkinPath.length_zero] at hP_len
      omega
    · have hγeq : P.1 = SkewMotzkinPath.flatCons γ := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := hγeq ▸ P.2
      have hle := patternHeight_flatCons_le_of_constrained hcon
      rw [← hγeq] at hle
      omega
    · have hαβeq : P.1 = SkewMotzkinPath.archUD α β := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := hαβeq ▸ P.2
      rw [isPatternHeightConstrained_archUD] at hcon
      rcases hcon with ⟨hβle_arch, hαc, hβc⟩
      have hPh : (SkewMotzkinPath.archUD α β).patternHeight π = k := hαβeq ▸ hP_h
      have hsplit := (SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mp ⟨hPh, hβle_arch⟩
      have hlen_sum : α.length + β.length + 2 = n := by
        simpa [hαβeq] using hP_len
      refine ⟨Sum.inl ⟨(α.length, β.length), (⟨α, hαc⟩, ⟨β, hβc⟩)⟩, ?_, ?_⟩
      · simp only [T, T₁, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
      · exact Subtype.ext hαβeq.symm
    · have hαeq : P.1 = SkewMotzkinPath.archUL α hαne := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUL α hαne) := hαeq ▸ P.2
      rw [isPatternHeightConstrained_archUL] at hcon
      have hPh : (SkewMotzkinPath.archUL α hαne).patternHeight π = k := hαeq ▸ hP_h
      have hαh := (SkewMotzkinPath.patternHeight_archUL_eq_iff hαne hk).mp hPh
      have hlen_sum : α.length + 2 = n := by simpa [hαeq] using hP_len
      refine ⟨Sum.inr (Sum.inr ⟨α, hcon⟩), ?_, ?_⟩
      · simp only [T, T₃, A, Finset.inr_mem_disjSum, Finset.mem_filter,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, hαh⟩
      · exact Subtype.ext hαeq.symm
    · have hαγeq : P.1 = SkewMotzkinPath.archULF α hαne γ := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archULF α hαne γ) := hαγeq ▸ P.2
      rw [isPatternHeightConstrained_archULF] at hcon
      rcases hcon with ⟨hγ0, hαc, hγc⟩
      have hPh : (SkewMotzkinPath.archULF α hαne γ).patternHeight π = k := hαγeq ▸ hP_h
      have hαh := (SkewMotzkinPath.patternHeight_archULF_eq_iff hαne hγ0 hk).mp hPh
      have hlen_sum : α.length + γ.length + 3 = n := by
        simpa [hαγeq] using hP_len
      have hn2 : n ≠ 2 := by omega
      refine ⟨Sum.inr (Sum.inl ⟨(α.length, γ.length), (⟨α, hαc⟩, ⟨γ, hγc⟩)⟩), ?_, ?_⟩
      · simp only [T, T₂, A, C, hn2, ↓reduceIte, Finset.inr_mem_disjSum,
          Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hαh⟩, ⟨trivial, hγ0⟩⟩
      · exact Subtype.ext hαγeq.symm

private lemma reorg_X_sq_mul_add_one {R : Type*} [Semiring R] (f g h : R⟦X⟧) :
    X ^ 2 * f * ((X * g + 1) + h) =
      X ^ 2 * f * h + X * (X ^ 2 * f * g) + X ^ 2 * f := by
  have hcomm : f * X = X * f := by
    ext m
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j X),
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h0 : ∑ x ∈ Finset.range m, coeff x f * coeff (m + 1 - x) (X : R⟦X⟧) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_range] at hx
          rw [coeff_X, ite_eq_right (by omega), mul_zero]
      rw [h0, zero_add, Nat.sub_self, Nat.add_sub_cancel_left]
      simp [coeff_X]
  have hX : X ^ 2 * (X * f) = X * (X ^ 2 * f) := by
    rw [← mul_assoc, pow_two, mul_assoc X X X, ← pow_two, mul_assoc]
  rw [add_assoc (X * g) 1 h, mul_add, mul_add, mul_one]
  calc
    X ^ 2 * f * (X * g) + (X ^ 2 * f + X ^ 2 * f * h)
        = X ^ 2 * (f * X) * g + X ^ 2 * f + X ^ 2 * f * h := by
          simp only [mul_assoc, add_assoc]
    _ = X * (X ^ 2 * f) * g + X ^ 2 * f + X ^ 2 * f * h := by
          rw [hcomm, hX]
    _ = X ^ 2 * f * h + X * (X ^ 2 * f * g) + X ^ 2 * f := by
          simp only [mul_assoc, add_assoc, add_comm]

private lemma reorg_X_sq_mul_add_one' {R : Type*} [Semiring R] (f g h : R⟦X⟧) :
    X ^ 2 * f * (h + X * g + 1) =
      X ^ 2 * f * h + X * (X ^ 2 * f * g) + X ^ 2 * f := by
  rw [add_assoc h (X * g) 1, add_comm h (X * g + 1), reorg_X_sq_mul_add_one]

/-- **Skew Motzkin first-return recurrence** (Section 3.2): for every pattern `π` over any
semiring `R`, `skewMotzkinConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) (X ^ 2)
  (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)`. -/
theorem isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) :
    IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) (X ^ 2)
      (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
      (skewMotzkinConstrainedFiberSeries R π) := by
  intro k hk
  have hk2 : max (patternAmplitude π + 1) 2 ≤ k := by omega
  ext n
  have hreorg := reorg_X_sq_mul_add_one
    (skewMotzkinConstrainedFiberSeries R π (k - 1))
    (skewMotzkinConstrainedFiberSeries R π 0)
    (partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) k)
  rw [hreorg, map_add, map_add, coeff_skewMotzkinConstrainedFiberSeries]
  by_cases hn2 : n < 2
  · have h0lhs : ((finite_skewMotzkinConstrainedPath π n).toFinset.filter
        fun P ↦ P.1.patternHeight π = k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hlen : P.1.length = n := by simpa using hP
      have h0 := not_one_le_length_arch_lt_two (by omega) π P.2
      omega
    have h0a : coeff n (X ^ 2 * skewMotzkinConstrainedFiberSeries R π (k - 1) *
        partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) k) = 0 := by
      rw [coeff_X_sq_mul_conv, ite_eq_left hn2]
    have h0b : coeff n (X * (X ^ 2 * skewMotzkinConstrainedFiberSeries R π (k - 1) *
        skewMotzkinConstrainedFiberSeries R π 0)) = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [coeff_succ_X_mul, coeff_X_sq_mul_conv, ite_eq_left (by omega)]
    have h0c : coeff n (X ^ 2 * skewMotzkinConstrainedFiberSeries R π (k - 1)) = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [h0lhs, h0a, h0b, h0c]
    simp
  · have hn : 2 ≤ n := by omega
    rw [card_skewMotzkinConstrained_eq_conv π hk2 hn, Nat.cast_add, Nat.cast_add]
    congr 1
    · congr 1
      · rw [coeff_X_sq_mul_conv, ite_eq_right hn2, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [Nat.cast_mul, coeff_skewMotzkinConstrainedFiberSeries]
        congr 1
        have hfn : skewMotzkinConstrainedFiberSeries R π =
            statFiberSeries R (fun P : SkewMotzkinConstrainedPath π ↦ P.1.length)
              (finite_skewMotzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
          funext (skewMotzkinConstrainedFiberSeries_def R π)
        rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]
      · by_cases hneq2 : n = 2
        · subst hneq2
          simp only [↓reduceIte, Nat.cast_zero]
          have hcoeff : coeff 2 (X * (X ^ 2 * skewMotzkinConstrainedFiberSeries R π (k - 1) *
              skewMotzkinConstrainedFiberSeries R π 0)) = 0 := by
            rw [coeff_succ_X_mul, coeff_X_sq_mul_conv, ite_eq_left (by omega)]
          exact hcoeff.symm
        · have hn3 : 3 ≤ n := by omega
          simp only [hneq2, ↓reduceIte, Nat.cast_sum]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
          rw [coeff_succ_X_mul, coeff_X_sq_mul_conv, ite_eq_right (by omega)]
          simp only [Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun ab _ ↦ ?_
          rw [Nat.cast_mul, coeff_skewMotzkinConstrainedFiberSeries,
            coeff_skewMotzkinConstrainedFiberSeries]
    · rw [coeff_X_pow_mul', ite_eq_left hn, coeff_skewMotzkinConstrainedFiberSeries]

/-- **Skew Motzkin first-return recurrence for positive-amplitude patterns**: whenever
`1 ≤ patternAmplitude π`, `skewMotzkinConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (patternAmplitude π) (X ^ 2)
  (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)`. -/
theorem isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries_of_one_le (R : Type*)
    [Semiring R] {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    IsAnchoredMobiusRecurrence (patternAmplitude π) (X ^ 2)
      (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
      (skewMotzkinConstrainedFiberSeries R π) := by
  simpa [max_eq_left hr] using
    isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries R π

/-- Generating series of constrained skew Motzkin paths `P ∈ \mathcal{SM}^{h_\pi,\ge}` with
`P.patternHeight π = 0` that contain an occurrence of `π` (`π <:+: P.toList`). -/
noncomputable def skewMotzkinGroundOccSeries (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) : R⟦X⟧ :=
  mk fun n ↦
    ((((finite_skewMotzkinConstrainedPath π n).toFinset).filter
      fun P ↦ P.1.patternHeight π = 0 ∧ π <:+: P.1.toList).card : R)

/-- Definitional unfolding of `skewMotzkinGroundOccSeries`. -/
theorem skewMotzkinGroundOccSeries_def (R : Type*) [Semiring R] (π : List SkewMotzkinStep) :
    skewMotzkinGroundOccSeries R π =
      mk fun n ↦
        ((((finite_skewMotzkinConstrainedPath π n).toFinset).filter
          fun P ↦ P.1.patternHeight π = 0 ∧ π <:+: P.1.toList).card : R) := rfl

@[simp, grind =]
theorem coeff_skewMotzkinGroundOccSeries (R : Type*) [Semiring R] (π : List SkewMotzkinStep)
    (n : ℕ) :
    coeff n (skewMotzkinGroundOccSeries R π) =
      ((((finite_skewMotzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = 0 ∧ π <:+: P.1.toList).card : R) :=
  coeff_mk n _

private lemma ne_zero_of_infix_ne_nil {π : List SkewMotzkinStep} (hπ : π ≠ [])
    {α : SkewMotzkinPath} (hinf : π <:+: α.toList) : α ≠ 0 := by
  rintro rfl
  rcases hinf with ⟨u, v, heq⟩
  have hlen := congrArg List.length heq
  simp only [SkewMotzkinPath.toList_zero, List.length_append, List.length_nil] at hlen
  exact hπ (List.length_eq_zero_iff.mp (by omega))

private lemma card_skewMotzkinConstrained_one_of_amplitude_zero
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hr : patternAmplitude π = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    (((finite_skewMotzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = 1).card =
      ∑ ab ∈ Finset.antidiagonal (n - 2),
        (((finite_skewMotzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = 0 ∧ π <:+: α.1.toList).card *
        (((finite_skewMotzkinConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ 1).card +
      (if n = 2 then 0
      else ∑ ab ∈ Finset.antidiagonal (n - 3),
        (((finite_skewMotzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = 0 ∧ π <:+: α.1.toList).card *
        (((finite_skewMotzkinConstrainedPath π ab.2).toFinset).filter
          fun γ ↦ γ.1.patternHeight π = 0).card) +
      (((finite_skewMotzkinConstrainedPath π (n - 2)).toFinset).filter
        fun α ↦ α.1.patternHeight π = 0 ∧ π <:+: α.1.toList).card := by
  classical
  let A : ℕ → Finset (SkewMotzkinConstrainedPath π) := fun i ↦
    ((finite_skewMotzkinConstrainedPath π i).toFinset).filter
      fun α ↦ α.1.patternHeight π = 0 ∧ π <:+: α.1.toList
  let B : ℕ → Finset (SkewMotzkinConstrainedPath π) := fun j ↦
    ((finite_skewMotzkinConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ 1
  let C : ℕ → Finset (SkewMotzkinConstrainedPath π) := fun j ↦
    ((finite_skewMotzkinConstrainedPath π j).toFinset).filter fun γ ↦ γ.1.patternHeight π = 0
  let T₁ : Finset (Σ ab : ℕ × ℕ, SkewMotzkinConstrainedPath π × SkewMotzkinConstrainedPath π) :=
    (Finset.antidiagonal (n - 2)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
  let T₂ : Finset (Σ ab : ℕ × ℕ, SkewMotzkinConstrainedPath π × SkewMotzkinConstrainedPath π) :=
    if n = 2 then ∅ else (Finset.antidiagonal (n - 3)).sigma fun ab ↦ A ab.1 ×ˢ C ab.2
  let T₃ : Finset (SkewMotzkinConstrainedPath π) := A (n - 2)
  let T := Finset.disjSum T₁ (Finset.disjSum T₂ T₃)
  let S : Finset (SkewMotzkinConstrainedPath π) :=
    ((finite_skewMotzkinConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π = 1
  have hTcard : T.card =
      ∑ ab ∈ Finset.antidiagonal (n - 2), (A ab.1).card * (B ab.2).card +
      (if n = 2 then 0
        else ∑ ab ∈ Finset.antidiagonal (n - 3), (A ab.1).card * (C ab.2).card) +
      (A (n - 2)).card := by
    rw [Finset.card_disjSum, Finset.card_disjSum, sum_antidiagonal_card_set (n - 2) A B]
    have hT₂ : T₂.card = if n = 2 then 0
        else ∑ ab ∈ Finset.antidiagonal (n - 3), (A ab.1).card * (C ab.2).card := by
      by_cases hn2 : n = 2
      · simp only [T₂, hn2, ↓reduceIte, Finset.card_empty]
      · simp only [T₂, hn2, ↓reduceIte, sum_antidiagonal_card_set (n - 3) A C]
    rw [hT₂, add_assoc]
  rw [← hTcard]
  change S.card = T.card
  refine (Finset.card_bij (s := T) (t := S)
    (fun x hx ↦ match x with
      | Sum.inl ⟨_, ⟨α, β⟩⟩ =>
        ⟨SkewMotzkinPath.archUD α.1 β.1, by
          have hx' := Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp hx)
          have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
          have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
          have hβle : β.1.patternHeight π ≤ (SkewMotzkinPath.archUD α.1 0).patternHeight π := by
            rw [SkewMotzkinPath.patternHeight_archUD_zero_of_infix hα.2, hα.1, zero_add]
            exact hβ
          exact (isPatternHeightConstrained_archUD π α.1 β.1).mpr
            ⟨hβle, α.2, β.2⟩⟩
      | Sum.inr (Sum.inl ⟨_, ⟨α, γ⟩⟩) =>
        ⟨SkewMotzkinPath.archULF α.1
          (ne_zero_of_infix_ne_nil hπ (by
            have hx' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
            by_cases hn2 : n = 2
            · simp [T₂, hn2] at hx'
            · dsimp only [T₂] at hx'
              rw [ite_eq_right hn2, Finset.mem_sigma] at hx'
              exact (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2.2))
          γ.1, by
            have hx' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
            have hγ0 : γ.1.patternHeight π = 0 := by
              by_cases hn2 : n = 2
              · simp [T₂, hn2] at hx'
              · dsimp only [T₂] at hx'
                rw [ite_eq_right hn2, Finset.mem_sigma] at hx'
                exact (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
            exact (isPatternHeightConstrained_archULF π α.1 _ γ.1).mpr
              ⟨hγ0, α.2, γ.2⟩⟩
      | Sum.inr (Sum.inr α) =>
        ⟨SkewMotzkinPath.archUL α.1
          (ne_zero_of_infix_ne_nil hπ
            (Finset.mem_filter.mp
              (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx))).2.2),
          (isPatternHeightConstrained_archUL π α.1 _).mpr α.2⟩)
    ?_ ?_ ?_).symm
  · rintro (⟨ab, ⟨α, β⟩⟩ | (⟨ab, ⟨α, γ⟩⟩ | α)) hx
    · simp only [T, T₁, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαl, hαh⟩, ⟨hβl, hβle⟩⟩
      have hP := ((patternHeight_archUD_eq_one_and_le_of_amplitude_zero hr α.1 β.1).mpr
        ⟨hαh, hβle⟩).1
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_archUD]
      exact ⟨by omega, hP⟩
    · have hx' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
      by_cases hn2 : n = 2
      · simp [T₂, hn2] at hx'
      · simp only [T₂, hn2, ↓reduceIte, A, C, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq] at hx'
        rcases hx' with ⟨hab, ⟨hαl, hαh⟩, ⟨hγl, hγ0⟩⟩
        have hαne : α.1 ≠ 0 := ne_zero_of_infix_ne_nil hπ hαh.2
        have hP : (SkewMotzkinPath.archULF α.1 hαne γ.1).patternHeight π = 1 :=
          (patternHeight_archULF_eq_one_of_amplitude_zero hr hαne hγ0).mpr hαh
        simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          SkewMotzkinPath.length_archULF]
        exact ⟨by omega, hP⟩
    · have hx' := Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx)
      simp only [T₃, A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx'
      rcases hx' with ⟨hαl, hαh⟩
      have hαne : α.1 ≠ 0 := ne_zero_of_infix_ne_nil hπ hαh.2
      have hP : (SkewMotzkinPath.archUL α.1 hαne).patternHeight π = 1 :=
        (patternHeight_archUL_eq_one_of_amplitude_zero hr hαne).mpr hαh
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_archUL]
      exact ⟨by omega, hP⟩
  · rintro (⟨ab₁, ⟨α₁, β₁⟩⟩ | (⟨ab₁, ⟨α₁, γ₁⟩⟩ | α₁)) hx₁
      (⟨ab₂, ⟨α₂, β₂⟩⟩ | (⟨ab₂, ⟨α₂, γ₂⟩⟩ | α₂)) hx₂ heq
    · simp only [T, T₁, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg Sum.inl (archUD_sigma_inj (fun P ↦ P.1.length)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hx₁' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx₁)
      have hx₂' := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx₂)
      by_cases hn2 : n = 2
      · simp [T₂, hn2] at hx₁'
      · simp only [T₂, hn2, ↓reduceIte, A, C, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq] at hx₁' hx₂'
        have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq)
        simp only [SkewMotzkinPath.firstReturnEquiv_archULF, Sum.inr.injEq, Prod.mk.injEq,
          Subtype.mk.injEq] at hfr
        rcases hfr with ⟨hα, hγ⟩
        have hα_sub : α₁ = α₂ := Subtype.ext hα
        have hγ_sub : γ₁ = γ₂ := Subtype.ext hγ
        have hab : ab₁ = ab₂ := by
          ext <;> [exact hx₁'.2.1.1.symm.trans (hα ▸ hx₂'.2.1.1);
            exact hx₁'.2.2.1.symm.trans (hγ ▸ hx₂'.2.2.1)]
        subst hab; subst hα_sub; subst hγ_sub; rfl
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq)
      simp only [SkewMotzkinPath.firstReturnEquiv_archUL, Sum.inr.injEq, Sum.inl.injEq,
        Subtype.mk.injEq] at hfr
      have hα_sub : α₁ = α₂ := Subtype.ext hfr
      subst hα_sub; rfl
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_len : P.1.length = n := by simpa [S] using hP'.1
    have hP_h : P.1.patternHeight π = 1 := hP'.2
    rcases hx : SkewMotzkinPath.firstReturnEquiv P.1 with
      u | γ | ⟨α, β⟩ | ⟨α, hαne⟩ | ⟨⟨α, hαne⟩, γ⟩
    · have h0 : P.1 = 0 := SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      rw [h0, SkewMotzkinPath.length_zero] at hP_len
      omega
    · have hγeq : P.1 = SkewMotzkinPath.flatCons γ := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := hγeq ▸ P.2
      have hle := patternHeight_flatCons_le_of_constrained hcon
      rw [← hγeq, hr] at hle
      omega
    · have hαβeq : P.1 = SkewMotzkinPath.archUD α β := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := hαβeq ▸ P.2
      rw [isPatternHeightConstrained_archUD] at hcon
      rcases hcon with ⟨hβle_arch, hαc, hβc⟩
      have hPh : (SkewMotzkinPath.archUD α β).patternHeight π = 1 := hαβeq ▸ hP_h
      have hsplit := (patternHeight_archUD_eq_one_and_le_of_amplitude_zero hr α β).mp
        ⟨hPh, hβle_arch⟩
      have hlen_sum : α.length + β.length + 2 = n := by
        simpa [hαβeq] using hP_len
      refine ⟨Sum.inl ⟨(α.length, β.length), (⟨α, hαc⟩, ⟨β, hβc⟩)⟩, ?_, ?_⟩
      · simp only [T, T₁, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
      · exact Subtype.ext hαβeq.symm
    · have hαeq : P.1 = SkewMotzkinPath.archUL α hαne := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUL α hαne) := hαeq ▸ P.2
      rw [isPatternHeightConstrained_archUL] at hcon
      have hPh : (SkewMotzkinPath.archUL α hαne).patternHeight π = 1 := hαeq ▸ hP_h
      have hαh := (patternHeight_archUL_eq_one_of_amplitude_zero hr hαne).mp hPh
      have hlen_sum : α.length + 2 = n := by simpa [hαeq] using hP_len
      refine ⟨Sum.inr (Sum.inr ⟨α, hcon⟩), ?_, ?_⟩
      · simp only [T, T₃, A, Finset.inr_mem_disjSum, Finset.mem_filter,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, hαh⟩
      · exact Subtype.ext hαeq.symm
    · have hαγeq : P.1 = SkewMotzkinPath.archULF α hαne γ := by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hx
      have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archULF α hαne γ) := hαγeq ▸ P.2
      rw [isPatternHeightConstrained_archULF] at hcon
      rcases hcon with ⟨hγ0, hαc, hγc⟩
      have hPh : (SkewMotzkinPath.archULF α hαne γ).patternHeight π = 1 := hαγeq ▸ hP_h
      have hαh := (patternHeight_archULF_eq_one_of_amplitude_zero hr hαne hγ0).mp hPh
      have hlen_sum : α.length + γ.length + 3 = n := by
        simpa [hαγeq] using hP_len
      have hn2 : n ≠ 2 := by omega
      refine ⟨Sum.inr (Sum.inl ⟨(α.length, γ.length), (⟨α, hαc⟩, ⟨γ, hγc⟩)⟩), ?_, ?_⟩
      · simp only [T, T₂, A, C, hn2, ↓reduceIte, Finset.inr_mem_disjSum,
          Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hαh⟩, ⟨trivial, hγ0⟩⟩
      · exact Subtype.ext hαγeq.symm

/-- Exact `r_π = 0, k = 1` skew Motzkin recurrence when `π ≠ []` and `patternAmplitude π = 0`:
`A_1(X) = X^2 * skewMotzkinGroundOccSeries R π * (A_0(X) + A_1(X) + X * A_0(X) + 1)`. -/
theorem skewMotzkinConstrainedFiberSeries_one_eq_of_amplitude_zero (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hr : patternAmplitude π = 0) :
    skewMotzkinConstrainedFiberSeries R π 1 =
      X ^ 2 * skewMotzkinGroundOccSeries R π *
        (partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) 1 +
          X * skewMotzkinConstrainedFiberSeries R π 0 + 1) := by
  ext n
  have hreorg := reorg_X_sq_mul_add_one'
    (skewMotzkinGroundOccSeries R π)
    (skewMotzkinConstrainedFiberSeries R π 0)
    (partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) 1)
  rw [hreorg, map_add, map_add, coeff_skewMotzkinConstrainedFiberSeries]
  by_cases hn2 : n < 2
  · have h0lhs : ((finite_skewMotzkinConstrainedPath π n).toFinset.filter
        fun P ↦ P.1.patternHeight π = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hlen : P.1.length = n := by simpa using hP
      have h0 := not_one_le_length_arch_lt_two (by omega) π P.2
      omega
    have h0a : coeff n (X ^ 2 * skewMotzkinGroundOccSeries R π *
        partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) 1) = 0 := by
      rw [coeff_X_sq_mul_conv, ite_eq_left hn2]
    have h0b : coeff n (X * (X ^ 2 * skewMotzkinGroundOccSeries R π *
        skewMotzkinConstrainedFiberSeries R π 0)) = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [coeff_succ_X_mul, coeff_X_sq_mul_conv, ite_eq_left (by omega)]
    have h0c : coeff n (X ^ 2 * skewMotzkinGroundOccSeries R π) = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [h0lhs, h0a, h0b, h0c]
    simp
  · have hn : 2 ≤ n := by omega
    rw [card_skewMotzkinConstrained_one_of_amplitude_zero hπ hr hn, Nat.cast_add, Nat.cast_add]
    congr 1
    · congr 1
      · rw [coeff_X_sq_mul_conv, ite_eq_right hn2, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [Nat.cast_mul, coeff_skewMotzkinGroundOccSeries]
        congr 1
        have hfn : skewMotzkinConstrainedFiberSeries R π =
            statFiberSeries R (fun P : SkewMotzkinConstrainedPath π ↦ P.1.length)
              (finite_skewMotzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
          funext (skewMotzkinConstrainedFiberSeries_def R π)
        rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]
      · by_cases hneq2 : n = 2
        · subst hneq2
          simp only [↓reduceIte, Nat.cast_zero]
          have hcoeff : coeff 2 (X * (X ^ 2 * skewMotzkinGroundOccSeries R π *
              skewMotzkinConstrainedFiberSeries R π 0)) = 0 := by
            rw [coeff_succ_X_mul, coeff_X_sq_mul_conv, ite_eq_left (by omega)]
          exact hcoeff.symm
        · have hn3 : 3 ≤ n := by omega
          simp only [hneq2, ↓reduceIte, Nat.cast_sum]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
          rw [coeff_succ_X_mul, coeff_X_sq_mul_conv, ite_eq_right (by omega)]
          simp only [Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun ab _ ↦ ?_
          rw [Nat.cast_mul, coeff_skewMotzkinGroundOccSeries,
            coeff_skewMotzkinConstrainedFiberSeries]
    · rw [coeff_X_pow_mul', ite_eq_left hn, coeff_skewMotzkinGroundOccSeries]

/-- Explicit `r_π = 0, k = 1` counterexample for skew Motzkin paths with `π = [.flat]`: at
`k = 1`, `coeff 2 (skewMotzkinConstrainedFiberSeries ℤ [.flat] 1) = 0`, whereas
`coeff 2 (X ^ 2 * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 *
  ((X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1) +
    partialSeriesSum (skewMotzkinConstrainedFiberSeries ℤ [.flat]) 1)) = 2`. -/
theorem not_isAnchoredMobiusRecurrence_zero_skewMotzkin_flat :
    ¬ IsAnchoredMobiusRecurrence 0 (X ^ 2)
      (X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1)
      (skewMotzkinConstrainedFiberSeries ℤ [.flat]) := by
  intro hrec
  have h1 := congrArg (coeff 2) (hrec 1 (le_refl 1))
  have hlhs : coeff 2 (skewMotzkinConstrainedFiberSeries ℤ [.flat] 1) = 0 := by
    rw [skewMotzkinConstrainedFiberSeries_one_eq_of_amplitude_zero ℤ (by decide) rfl]
    have hreorg := reorg_X_sq_mul_add_one'
      (skewMotzkinGroundOccSeries ℤ [.flat])
      (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0)
      (partialSeriesSum (skewMotzkinConstrainedFiberSeries ℤ [.flat]) 1)
    rw [hreorg, map_add, map_add, coeff_X_sq_mul_conv, ite_eq_right (by omega), Nat.sub_self,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_succ_X_mul, coeff_X_sq_mul_conv,
      ite_eq_left (by omega), coeff_X_pow_mul', ite_eq_left (le_refl 2), Nat.sub_self,
      coeff_skewMotzkinGroundOccSeries]
    have hempty : ((finite_skewMotzkinConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 0 ∧ [.flat] <:+: P.1.toList) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP ⟨_, hinf⟩
      have hlen0 : P.1.length = 0 := by simpa using hP
      have hnil : P.1.toList = [] := List.length_eq_zero_iff.mp hlen0
      rw [hnil] at hinf
      rcases hinf with ⟨u, v, heq⟩
      have hlen := congrArg List.length heq
      simp at hlen
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, zero_add]
  have hrhs : coeff 2 (X ^ 2 * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 *
      ((X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1) +
        partialSeriesSum (skewMotzkinConstrainedFiberSeries ℤ [.flat]) 1)) = 2 := by
    have hreorg := reorg_X_sq_mul_add_one
      (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0)
      (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0)
      (partialSeriesSum (skewMotzkinConstrainedFiberSeries ℤ [.flat]) 1)
    rw [hreorg, map_add, map_add, coeff_X_sq_mul_conv, ite_eq_right (by omega), Nat.sub_self,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_succ_X_mul, coeff_X_sq_mul_conv,
      ite_eq_left (by omega), coeff_X_pow_mul', ite_eq_left (le_refl 2), Nat.sub_self,
      coeff_skewMotzkinConstrainedFiberSeries, coeff_partialSeriesSum, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, coeff_skewMotzkinConstrainedFiberSeries,
      coeff_skewMotzkinConstrainedFiberSeries]
    have h0card : ((finite_skewMotzkinConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨0, isPatternHeightConstrained_zero [.flat]⟩, ?_⟩
      ext P
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, _⟩
        ext1
        exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
      · rintro rfl
        exact ⟨rfl, SkewMotzkinPath.patternHeight_zero [.flat]⟩
    have h1card : ((finite_skewMotzkinConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hlen0 : P.1.length = 0 := by simpa using hP
      have hP0 : P.1 = 0 := (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen0
      rw [hP0, SkewMotzkinPath.patternHeight_zero] at hPk
      omega
    rw [h0card, h1card]
    norm_num
  rw [hlhs, hrhs] at h1
  norm_num at h1

end SkewMotzkinRecurrence

end Papers.arxiv_2110_02831
