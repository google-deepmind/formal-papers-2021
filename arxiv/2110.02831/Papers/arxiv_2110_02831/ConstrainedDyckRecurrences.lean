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

public import Papers.arxiv_2110_02831.ConstrainedDefs

/-!
# Dyck, Motzkin Benchmark, and Skew Dyck Constrained Recurrences

This module proves the first-return generating-series recurrences for pattern-height constrained
Dyck paths (`arXiv:2110.02831v2` Section 3.1), the Section 1 Motzkin enumeration theorem for
height-constrained Dyck paths ($\mathcal{D}^{h,\ge}$), and the skew Dyck recurrence (`Section 3.2`),
together with shared pattern-height and convolution helpers.

## Main declarations

- `isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries`,
  `isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le`,
  `not_isAnchoredMobiusRecurrence_zero_dyck_flat`: Dyck recurrence at anchor
  `max (patternAmplitude π) 1` (and `patternAmplitude π` when `1 ≤ patternAmplitude π`) plus the
  `π = [.flat]` counterexample at `r = 0, k = 1`.
- `dyckConstrainedFiberSeries_up_zero`,
  `isAnchoredMobiusRecurrence_zero_dyckConstrainedFiberSeries_up`,
  `dyckConstrainedFiberSeries_up_eq_heightConstrainedDyckSeries`,
  `dyckConstrainedSeries_up_eq_motzkinSeries`,
  `coeff_dyckConstrainedSeries_up`: Section 1 Motzkin enumeration theorem for
  `DyckConstrainedPath [.up]` (OEIS A001006).
- `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_general`,
  `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries`,
  `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_of_flat_free`: skew Dyck
  recurrence $A_k = X A_{k-1} (1 + B_k)$.

## Source correspondence

- `arXiv:2110.02831v2`:
  - Section 1, Eq. ``: `dyckConstrainedFiberSeries_up_zero`,
    `isAnchoredMobiusRecurrence_zero_dyckConstrainedFiberSeries_up`,
    `dyckConstrainedFiberSeries_up_eq_heightConstrainedDyckSeries`,
    `dyckConstrainedSeries_up_eq_motzkinSeries`, `coeff_dyckConstrainedSeries_up`.
  - Section 3.1 (Dyck recurrence): `isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries`,
    `isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le`.
  - Section 3.2 (Skew Dyck recurrence):
    `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_general`,
    `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries`,
    `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_of_flat_free`.

## Formalization Notes

- For Dyck paths and a positive-length pattern `π` of amplitude `r_π = 0` (i.e. `π = F^m`,
  `m ≥ 1`), `A_0(x) = C(x)` and `A_1(x) = 0 ≠ x C(x)^2`, so `IsAnchoredMobiusRecurrence` holds
  from anchor `max r_π 1` (`k ≥ 2`) in general and from anchor `r_π` whenever `r_π ≥ 1` (plus at
  `r = 0` for `π = [.up]`).
-/

@[expose] public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

section ConvolutionHelpers

/-- Coefficient formula for `X * f * g` in `R⟦X⟧`. -/
theorem coeff_X_mul_conv {R : Type*} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    coeff n (X * f * g) =
      if n = 0 then 0
      else ∑ p ∈ Finset.antidiagonal (n - 1), coeff p.1 f * coeff p.2 g := by
  rw [mul_assoc]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right m.add_one_ne_zero, Nat.add_sub_cancel, coeff_succ_X_mul, coeff_mul]

/-- Coefficient formula for `X ^ 2 * f * g` in `R⟦X⟧`. -/
theorem coeff_X_sq_mul_conv {R : Type*} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    coeff n (X ^ 2 * f * g) =
      if n < 2 then 0
      else ∑ p ∈ Finset.antidiagonal (n - 2), coeff p.1 f * coeff p.2 g := by
  rw [mul_assoc, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · omega
  · exact coeff_mul (n - 2) f g
  · rfl
  · omega

/-- Sigma-finset cardinality identity matching antidiagonal convolution sums. -/
theorem sum_antidiagonal_card_set {α β : Type*} (n : ℕ) (S : ℕ → Finset α)
    (T : ℕ → Finset β) :
    ∑ ab ∈ Finset.antidiagonal n, (S ab.1).card * (T ab.2).card =
      ((Finset.antidiagonal n).sigma fun ab ↦ S ab.1 ×ˢ T ab.2).card := by
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun ab _ ↦ (Finset.card_product _ _).symm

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

end ConvolutionHelpers

section SharedPatternHeightHelpers

/-- Occurrence-height bound for concatenations `P = A ++ B`. -/
theorem concat_patternHeight_aux {P A B : SkewMotzkinPath}
    (hcat : P.toList = A.toList ++ B.toList) (π : List SkewMotzkinStep) :
    A.patternHeight π ≤ P.patternHeight π ∧
    B.patternHeight π ≤ P.patternHeight π ∧
    (∀ i ∈ occIndices π P.toList,
      P.occHeight π i ≤ A.patternHeight π ∨
      P.occHeight π i ≤ B.patternHeight π ∨
      P.occHeight π i = patternAmplitude π) := by
  have hPlen : P.toList.length = A.toList.length + B.toList.length := by simp [hcat]
  have hleft : ∀ i ∈ occIndices π A.toList,
      i ∈ occIndices π P.toList ∧ P.occHeight π i = A.occHeight π i := by
    intro i hi
    rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
    have hiP : i ∈ occIndices π P.toList := by
      rw [mem_occIndices, hPlen]
      refine ⟨by omega, ?_⟩
      rw [hcat, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega), hitake]
    refine ⟨hiP, ?_⟩
    have hcP := P.coe_occHeight π i
    have hcA := A.coe_occHeight π i
    rw [(mem_occIndices.mp hiP).2, hcat, List.take_append_of_le_length (by omega)] at hcP
    rw [hitake] at hcA; omega
  have hright : ∀ j ∈ occIndices π B.toList,
      A.toList.length + j ∈ occIndices π P.toList ∧
      P.occHeight π (A.toList.length + j) = B.occHeight π j := by
    intro j hj
    rcases mem_occIndices.mp hj with ⟨hjlen, hjtake⟩
    have hjP : A.toList.length + j ∈ occIndices π P.toList := by
      rw [mem_occIndices, hPlen]
      refine ⟨by omega, ?_⟩
      rw [hcat, ← List.drop_drop, List.drop_left, hjtake]
    refine ⟨hjP, ?_⟩
    have hcP := P.coe_occHeight π (A.toList.length + j)
    have hcB := B.coe_occHeight π j
    rw [(mem_occIndices.mp hjP).2] at hcP; rw [hjtake] at hcB
    have htakeP : P.toList.take (A.toList.length + j) = A.toList ++ B.toList.take j := by
      rw [hcat, List.take_append]
      simp
    have hendP : (SkewMotzkinStep.endPoint (0, 0) (A.toList ++ B.toList.take j)).2 =
        (SkewMotzkinStep.endPoint (0, 0) (B.toList.take j)).2 := by
      rw [SkewMotzkinStep.endPoint_append]
      set pA := SkewMotzkinStep.endPoint (0, 0) A.toList
      have hpA : pA = (0, 0) + pA := Prod.ext (Int.zero_add _).symm (Int.zero_add _).symm
      rw [hpA, SkewMotzkinStep.endPoint_add]
      have hpA2 : pA.2 = 0 := A.endPoint_snd
      dsimp; omega
    rw [htakeP, hendP] at hcP; omega
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [SkewMotzkinPath.patternHeight_def]
    exact Finset.sup_le fun i hi ↦
      (hleft i hi).2 ▸ SkewMotzkinPath.occHeight_le_patternHeight (hleft i hi).1
  · rw [SkewMotzkinPath.patternHeight_def]
    exact Finset.sup_le fun j hj ↦
      (hright j hj).2 ▸ SkewMotzkinPath.occHeight_le_patternHeight (hright j hj).1
  · rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
    rw [hPlen] at hilen
    by_cases hleA : i + π.length ≤ A.toList.length
    · have hiA : i ∈ occIndices π A.toList := by
        rw [mem_occIndices]; refine ⟨hleA, ?_⟩
        rw [hcat, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega)] at hitake
        exact hitake
      exact Or.inl ((hleft i hiA).2 ▸ SkewMotzkinPath.occHeight_le_patternHeight hiA)
    · by_cases hgeA : A.toList.length ≤ i
      · set j := i - A.toList.length
        have hij : A.toList.length + j = i := by omega
        have hjB : j ∈ occIndices π B.toList := by
          rw [mem_occIndices]; refine ⟨by omega, ?_⟩
          rw [← hij, hcat, ← List.drop_drop, List.drop_left] at hitake
          exact hitake
        exact Or.inr (Or.inl (hij ▸
          (hright j hjB).2 ▸ SkewMotzkinPath.occHeight_le_patternHeight hjB))
      · refine Or.inr (Or.inr (SkewMotzkinPath.occHeight_eq_patternAmplitude_of_exists_zero hi
          ⟨A.toList.length - i, by omega, ?_⟩))
        have hidx : i + (A.toList.length - i) = A.toList.length := by omega
        have hget : (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + (A.toList.length - i)]'(by
            simp [hPlen]; omega) =
            (SkewMotzkinStep.scanPoints (0, 0) A.toList)[A.toList.length]'(by simp) := by
          have h1 := SkewMotzkinStep.getElem_scanPoints_append_left (0, 0) A.toList B.toList
            (i := A.toList.length) le_rfl
          have hsc : SkewMotzkinStep.scanPoints (0, 0) P.toList =
              SkewMotzkinStep.scanPoints (0, 0) (A.toList ++ B.toList) :=
            congrArg (SkewMotzkinStep.scanPoints (0, 0)) hcat
          calc (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + (A.toList.length - i)]'(by
                  simp [hPlen]; omega)
              = (SkewMotzkinStep.scanPoints (0, 0) (A.toList ++ B.toList))[A.toList.length]'(by
                  simp) := by
                simp_rw [hsc, hidx]
            _ = _ := h1
        rw [hget, SkewMotzkinStep.getElem_scanPoints_length]; exact A.endPoint_snd

/-- Any pattern-height constrained path `flatCons γ` satisfies
`(flatCons γ).patternHeight π ≤ patternAmplitude π`. -/
theorem patternHeight_flatCons_le_of_constrained {π : List SkewMotzkinStep}
    {γ : SkewMotzkinPath} (hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ)) :
    (SkewMotzkinPath.flatCons γ).patternHeight π ≤ patternAmplitude π := by
  rw [isPatternHeightConstrained_flatCons] at hcon
  by_cases hr0 : patternAmplitude π = 0
  · by_cases hinf : π <:+: γ.toList
    · have h0 : γ.patternHeight π = 0 := hcon.1
      rw [SkewMotzkinPath.patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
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
    · rw [SkewMotzkinPath.patternHeight_flatCons_of_not_infix hinf]
      split_ifs <;> omega
  · have hno : ¬ π <:+: γ.toList := fun hinf ↦ by
      have hge := SkewMotzkinPath.patternAmplitude_le_patternHeight hinf
      omega
    rw [SkewMotzkinPath.patternHeight_flatCons_of_not_infix hno]
    split_ifs <;> omega

end SharedPatternHeightHelpers

section DyckRecurrence

private lemma not_infix_of_forall_eq_flat_of_isSkewDyck {π : List SkewMotzkinStep}
    (hπ : π ≠ []) (hflat : ∀ s ∈ π, s = .flat) {P : SkewMotzkinPath} (hP : P.IsSkewDyck) :
    ¬ π <:+: P.toList := by
  cases π with
  | nil => exact absurd rfl hπ
  | cons s₀ tail =>
    rintro ⟨u, v, heq⟩
    have hs₀ : s₀ = .flat := hflat s₀ List.mem_cons_self
    have hmem : SkewMotzkinStep.flat ∈ P.toList := by
      rw [← heq]
      simp [hs₀]
    exact hP .flat hmem rfl

private lemma dyckConstrainedFiberSeries_eq_zero_of_amplitude_zero {R : Type*} [Semiring R]
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hr : patternAmplitude π = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    dyckConstrainedFiberSeries R π k = 0 := by
  have hflat : ∀ s ∈ π, s = .flat := (patternAmplitude_eq_zero_iff π).mp hr
  ext n
  rw [coeff_dyckConstrainedFiberSeries, map_zero]
  have hempty : ((finite_dyckConstrainedPath π n).toFinset).filter
      (fun P ↦ P.1.patternHeight π = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro P _ hPk
    have hno := not_infix_of_forall_eq_flat_of_isSkewDyck hπ hflat P.2.1.isSkewDyck
    have h0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hno
    omega
  simp [hempty]

private lemma card_dyckConstrained_eq_conv (π : List SkewMotzkinStep) {k n : ℕ}
    (hk : max (patternAmplitude π + 1) 2 ≤ k) (hn : n ≠ 0) :
    (((finite_dyckConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = k).card =
      ∑ ab ∈ Finset.antidiagonal (n - 1),
        (((finite_dyckConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = k - 1).card *
        (((finite_dyckConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ k).card := by
  classical
  let A : ℕ → Finset (DyckConstrainedPath π) := fun i ↦
    ((finite_dyckConstrainedPath π i).toFinset).filter fun α ↦ α.1.patternHeight π = k - 1
  let B : ℕ → Finset (DyckConstrainedPath π) := fun j ↦
    ((finite_dyckConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ k
  let T : Finset (Σ ab : ℕ × ℕ, DyckConstrainedPath π × DyckConstrainedPath π) :=
    (Finset.antidiagonal (n - 1)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
  let S : Finset (DyckConstrainedPath π) :=
    ((finite_dyckConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π = k
  rw [sum_antidiagonal_card_set (n - 1) A B]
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
        exact ⟨(SkewMotzkinPath.isDyck_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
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
      SkewMotzkinPath.semilength_archUD]
    exact ⟨by omega, hP⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨ab₁, ⟨α₁, β₁⟩⟩
    rcases x₂ with ⟨ab₂, ⟨α₂, β₂⟩⟩
    simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact archUD_sigma_inj (ℓ := fun P ↦ P.1.semilength)
      hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq)
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_semi : P.1.semilength = n := by simpa [S] using hP'.1
    have hP_h : P.1.patternHeight π = k := hP'.2
    rcases (SkewMotzkinPath.isDyck_iff_firstReturn P.1).mp P.2.1 with
      h0 | ⟨α, β, hαd, hβd, hPeq⟩
    · rw [h0, SkewMotzkinPath.semilength_zero] at hP_semi
      exact absurd hP_semi.symm hn
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := by
        simpa [hPeq] using P.2.2
      rw [isPatternHeightConstrained_archUD] at hcon
      rcases hcon with ⟨hβle_arch, hαc, hβc⟩
      have hPh : (SkewMotzkinPath.archUD α β).patternHeight π = k := by
        simpa [hPeq] using hP_h
      have hsplit := (SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mp
        ⟨hPh, hβle_arch⟩
      have hsemi_sum : α.semilength + β.semilength + 1 = n := by
        simpa [hPeq] using hP_semi
      refine ⟨⟨(α.semilength, β.semilength), (⟨α, ⟨hαd, hαc⟩⟩, ⟨β, ⟨hβd, hβc⟩⟩)⟩, ?_, ?_⟩
      · simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
      · exact Subtype.ext hPeq.symm

/-- **Dyck first-return recurrence** (Section 3.1): for every pattern `π` over any semiring `R`,
the height-fiber generating series `dyckConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) X 0`. -/
theorem isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) :
    IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) X 0
      (dyckConstrainedFiberSeries R π) := by
  intro k hk
  have hk2 : max (patternAmplitude π + 1) 2 ≤ k := by omega
  ext n
  rw [zero_add, coeff_X_mul_conv, coeff_dyckConstrainedFiberSeries]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    have hempty : ((finite_dyckConstrainedPath π 0).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hsemi0 : P.1.semilength = 0 := by simpa using hP
      have hlen0 : P.1.length = 0 := by
        rw [← P.2.1.isSkewDyck.two_mul_semilength_eq_length, hsemi0]
      have hP0 : P.1 = 0 := (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen0
      rw [hP0, SkewMotzkinPath.patternHeight_zero] at hPk
      omega
    simp [hempty]
  · simp only [hn, ↓reduceIte]
    rw [card_dyckConstrained_eq_conv π hk2 hn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Nat.cast_mul, coeff_dyckConstrainedFiberSeries]
    congr 1
    have hfn : dyckConstrainedFiberSeries R π =
        statFiberSeries R (fun P : DyckConstrainedPath π ↦ P.1.semilength)
          (finite_dyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
      funext (dyckConstrainedFiberSeries_def R π)
    rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-- When `1 ≤ patternAmplitude π` (and in particular for every nonempty `flat`-free pattern),
`dyckConstrainedFiberSeries R π` satisfies `IsAnchoredMobiusRecurrence (patternAmplitude π) X 0`. -/
theorem isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    IsAnchoredMobiusRecurrence (patternAmplitude π) X 0 (dyckConstrainedFiberSeries R π) := by
  simpa [max_eq_left hr] using isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries R π

/-- Explicit `r_π = 0, k = 1` counterexample for Dyck paths with `π = [.flat]`: at `k = 1`,
`coeff 1 (dyckConstrainedFiberSeries ℤ [.flat] 1) = 0`, whereas
`coeff 1 (X * dyckConstrainedFiberSeries ℤ [.flat] 0 *
  (0 + partialSeriesSum (dyckConstrainedFiberSeries ℤ [.flat]) 1)) = 1`. -/
theorem not_isAnchoredMobiusRecurrence_zero_dyck_flat :
    ¬ IsAnchoredMobiusRecurrence 0 X 0 (dyckConstrainedFiberSeries ℤ [.flat]) := by
  intro hrec
  have h1 := congrArg (coeff 1) (hrec 1 (le_refl 1))
  have hlhs : coeff 1 (dyckConstrainedFiberSeries ℤ [.flat] 1) = 0 := by
    rw [dyckConstrainedFiberSeries_eq_zero_of_amplitude_zero (by decide) rfl (le_refl 1), map_zero]
  have hrhs : coeff 1 (X * dyckConstrainedFiberSeries ℤ [.flat] 0 *
      (0 + partialSeriesSum (dyckConstrainedFiberSeries ℤ [.flat]) 1)) = 1 := by
    have hsum1 : partialSeriesSum (dyckConstrainedFiberSeries ℤ [.flat]) 1 =
        dyckConstrainedFiberSeries ℤ [.flat] 0 := by
      rw [partialSeriesSum_succ,
        dyckConstrainedFiberSeries_eq_zero_of_amplitude_zero (by decide) rfl (le_refl 1),
        add_zero, partialSeriesSum_zero]
    rw [zero_add, hsum1, coeff_X_mul_conv]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_dyckConstrainedFiberSeries]
    have h0card : ((finite_dyckConstrainedPath [.flat] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.flat] = 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨0, SkewMotzkinPath.isDyck_zero,
        isPatternHeightConstrained_zero [.flat]⟩, ?_⟩
      ext P
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsemi, _⟩
        ext1
        have hlen : P.1.length = 0 := by
          rw [← P.2.1.isSkewDyck.two_mul_semilength_eq_length, hsemi]
        exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
      · rintro rfl
        exact ⟨rfl, SkewMotzkinPath.patternHeight_zero [.flat]⟩
    simp [h0card]
  rw [hlhs, hrhs] at h1
  norm_num at h1

end DyckRecurrence

section DyckMotzkinBenchmark

private lemma patternHeight_up_archUD_zero (α : SkewMotzkinPath) :
    (SkewMotzkinPath.archUD α 0).patternHeight [.up] = α.patternHeight [.up] + 1 := by
  by_cases hinf : [.up] <:+: α.toList
  · exact SkewMotzkinPath.patternHeight_archUD_zero_of_infix hinf
  · have hα0 : α.patternHeight [.up] = 0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hinf
    have hinf_arch : [.up] <:+: (SkewMotzkinPath.archUD α 0).toList := by
      refine ⟨[], α.toList ++ [.down], by simp⟩
    rw [SkewMotzkinPath.patternHeight_archUD_zero_of_not_infix hinf, ite_eq_left hinf_arch,
      patternAmplitude_up, hα0]

private lemma patternHeight_up_archUD_eq_one_and_le_iff (α β : SkewMotzkinPath) :
    (SkewMotzkinPath.archUD α β).patternHeight [.up] = 1 ∧
        β.patternHeight [.up] ≤ (SkewMotzkinPath.archUD α 0).patternHeight [.up] ↔
      α.patternHeight [.up] = 0 ∧ β.patternHeight [.up] ≤ 1 := by
  have hβ_arch : β.patternHeight [.up] ≤ (SkewMotzkinPath.archUD α β).patternHeight [.up] := by
    rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
      ← SkewMotzkinPath.pathHeight_eq_patternHeight_up]
    refine Int.ofNat_le.mp ?_
    rw [SkewMotzkinPath.coe_pathHeight, SkewMotzkinPath.coe_pathHeight]
    refine SkewMotzkinStep.maxOrdinate_le_iff (p₀ := (0, 0)).mpr fun pt hpt ↦ ?_
    have hcat : (SkewMotzkinPath.archUD α β).toList =
        (SkewMotzkinPath.archUD α 0).toList ++ β.toList := by simp
    have hshift : pt + SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList ∈
        SkewMotzkinStep.scanPoints (0, 0) (SkewMotzkinPath.archUD α β).toList := by
      rw [hcat, SkewMotzkinStep.mem_scanPoints_append]
      right
      have hsh := SkewMotzkinStep.scanPoints_add (0, 0)
        (SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList) β.toList
      have hz : ((0 : ℤ), (0 : ℤ)) +
          SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList =
          SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList :=
        Prod.ext (Int.zero_add _) (Int.zero_add _)
      rw [hz] at hsh
      rw [hsh]
      exact List.mem_map.mpr ⟨pt, hpt, rfl⟩
    have hle_max := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hshift
    have hend_snd : (SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList).2 = 0 :=
      (SkewMotzkinPath.archUD α 0).endPoint_snd
    dsimp only [Prod.snd_add] at hle_max
    omega
  have hα_arch : α.patternHeight [.up] + 1 ≤ (SkewMotzkinPath.archUD α β).patternHeight [.up] := by
    rw [← patternHeight_up_archUD_zero α,
      ← SkewMotzkinPath.pathHeight_eq_patternHeight_up (SkewMotzkinPath.archUD α 0),
      ← SkewMotzkinPath.pathHeight_eq_patternHeight_up (SkewMotzkinPath.archUD α β)]
    refine Int.ofNat_le.mp ?_
    rw [SkewMotzkinPath.coe_pathHeight, SkewMotzkinPath.coe_pathHeight]
    refine SkewMotzkinStep.maxOrdinate_le_iff (p₀ := (0, 0)).mpr fun pt hpt ↦ ?_
    have hcat : (SkewMotzkinPath.archUD α β).toList =
        (SkewMotzkinPath.archUD α 0).toList ++ β.toList := by simp
    have hmem : pt ∈ SkewMotzkinStep.scanPoints (0, 0) (SkewMotzkinPath.archUD α β).toList := by
      rw [hcat, SkewMotzkinStep.mem_scanPoints_append]
      exact Or.inl hpt
    exact SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hmem
  rw [patternHeight_up_archUD_zero α]
  constructor
  · rintro ⟨h1, hle⟩
    have hα0 : α.patternHeight [.up] = 0 := by omega
    rw [hα0, zero_add] at hle
    exact ⟨hα0, hle⟩
  · rintro ⟨hα0, hβ1⟩
    have hα_no : ¬ [.up] <:+: α.toList := fun hinf ↦ by
      have hge := SkewMotzkinPath.patternAmplitude_le_patternHeight hinf
      rw [patternAmplitude_up, hα0] at hge
      omega
    have hβ_no : ¬ [.up] <:+: β.toList ∨ β.patternHeight [.up] = 1 := by
      by_cases hb : β.patternHeight [.up] = 1
      · exact Or.inr hb
      · left
        intro hinf
        have hge := SkewMotzkinPath.patternAmplitude_le_patternHeight hinf
        rw [patternAmplitude_up] at hge
        omega
    have hle_max : (SkewMotzkinPath.archUD α β).patternHeight [.up] ≤ 1 := by
      rcases hβ_no with hβ_no | hβ1'
      · rw [SkewMotzkinPath.patternHeight_archUD_of_not_infix hα_no hβ_no, patternAmplitude_up]
        split_ifs <;> omega
      · rw [← SkewMotzkinPath.pathHeight_eq_patternHeight_up]
        refine Int.ofNat_le.mp ?_
        rw [SkewMotzkinPath.coe_pathHeight]
        refine SkewMotzkinStep.maxOrdinate_le_iff (p₀ := (0, 0)).mpr fun pt hpt ↦ ?_
        have hcat : (SkewMotzkinPath.archUD α β).toList =
            (SkewMotzkinPath.archUD α 0).toList ++ β.toList := by simp
        rw [hcat, SkewMotzkinStep.mem_scanPoints_append] at hpt
        rcases hpt with hpt₁ | hpt₂
        · have h1 := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hpt₁
          rw [← SkewMotzkinPath.coe_pathHeight, SkewMotzkinPath.pathHeight_eq_patternHeight_up,
            patternHeight_up_archUD_zero α, hα0] at h1
          omega
        · have hsh := SkewMotzkinStep.scanPoints_add (0, 0)
            (SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList) β.toList
          have hz : ((0 : ℤ), (0 : ℤ)) +
              SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList =
              SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList :=
            Prod.ext (Int.zero_add _) (Int.zero_add _)
          rw [hz] at hsh
          rw [hsh, List.mem_map] at hpt₂
          rcases hpt₂ with ⟨q, hq, rfl⟩
          have hq_le := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hq
          rw [← SkewMotzkinPath.coe_pathHeight, SkewMotzkinPath.pathHeight_eq_patternHeight_up,
            hβ1'] at hq_le
          have hend_snd :
              (SkewMotzkinStep.endPoint (0, 0) (SkewMotzkinPath.archUD α 0).toList).2 = 0 :=
            (SkewMotzkinPath.archUD α 0).endPoint_snd
          dsimp only [Prod.snd_add]
          omega
    refine ⟨le_antisymm hle_max (by omega), ?_⟩
    rw [hα0, zero_add]
    exact hβ1

/-- Initial fiber series for `π = [.up]` (Section 1): `dyckConstrainedFiberSeries R [.up] 0 = 1`,
since the empty path is the unique Dyck path avoiding `[.up]`. -/
@[simp]
theorem dyckConstrainedFiberSeries_up_zero (R : Type*) [Semiring R] :
    dyckConstrainedFiberSeries R [.up] 0 = 1 := by
  ext n
  rw [coeff_dyckConstrainedFiberSeries, coeff_one]
  cases n with
  | zero =>
    simp only [↓reduceIte]
    have hcard : ((finite_dyckConstrainedPath [.up] 0).toFinset.filter
        fun P ↦ P.1.patternHeight [.up] = 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨0, SkewMotzkinPath.isDyck_zero,
        isPatternHeightConstrained_zero [.up]⟩, ?_⟩
      ext P
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsemi, _⟩
        ext1
        have hlen : P.1.length = 0 := by
          rw [← P.2.1.isSkewDyck.two_mul_semilength_eq_length, hsemi]
        exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
      · rintro rfl
        exact ⟨rfl, SkewMotzkinPath.patternHeight_zero [.up]⟩
    simp [hcard]
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hempty : ((finite_dyckConstrainedPath [.up] (m + 1)).toFinset.filter
        fun P ↦ P.1.patternHeight [.up] = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP hP0
      have hsemi : P.1.semilength = m + 1 := by simpa using hP
      have hup : SkewMotzkinStep.up ∈ P.1.toList :=
        List.count_pos_iff.mp (by rw [← SkewMotzkinPath.semilength_def, hsemi]; omega)
      have hinf : [.up] <:+: P.1.toList := by
        rcases List.mem_iff_append.mp hup with ⟨u, v, heq⟩
        exact ⟨u, v, by simpa [List.append_assoc] using heq.symm⟩
      have hge := SkewMotzkinPath.patternAmplitude_le_patternHeight hinf
      rw [patternAmplitude_up, hP0] at hge
      omega
    simp [hempty]

/-- **Section 1 height-constrained Dyck recurrence** (Eq. ``): for `π = [.up]`, even
though `patternAmplitude [.up] = 1`, the generating-series recurrence
`D_k(X) = X * D_{k-1}(X) * ∑_{i=0}^k D_i(X)` holds for **every** `k ≥ 1` (`r = 0`). -/
theorem isAnchoredMobiusRecurrence_zero_dyckConstrainedFiberSeries_up (R : Type*) [Semiring R] :
    IsAnchoredMobiusRecurrence 0 X 0 (dyckConstrainedFiberSeries R [.up]) := by
  intro k hk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    ext n
    rw [zero_add, coeff_X_mul_conv, coeff_dyckConstrainedFiberSeries]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      have hempty : ((finite_dyckConstrainedPath [.up] 0).toFinset.filter
          fun P ↦ P.1.patternHeight [.up] = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P hP hP1
        have hsemi0 : P.1.semilength = 0 := by simpa using hP
        have hlen0 : P.1.length = 0 := by
          rw [← P.2.1.isSkewDyck.two_mul_semilength_eq_length, hsemi0]
        have hP0 : P.1 = 0 := (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen0
        rw [hP0, SkewMotzkinPath.patternHeight_zero] at hP1
        omega
      simp [hempty]
    · simp only [hn, ↓reduceIte]
      classical
      let A : ℕ → Finset (DyckConstrainedPath [.up]) := fun i ↦
        ((finite_dyckConstrainedPath [.up] i).toFinset).filter fun α ↦ α.1.patternHeight [.up] = 0
      let B : ℕ → Finset (DyckConstrainedPath [.up]) := fun j ↦
        ((finite_dyckConstrainedPath [.up] j).toFinset).filter fun β ↦ β.1.patternHeight [.up] ≤ 1
      let T : Finset (Σ ab : ℕ × ℕ, DyckConstrainedPath [.up] × DyckConstrainedPath [.up]) :=
        (Finset.antidiagonal (n - 1)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2
      let S : Finset (DyckConstrainedPath [.up]) :=
        ((finite_dyckConstrainedPath [.up] n).toFinset).filter fun P ↦ P.1.patternHeight [.up] = 1
      have hcard : S.card = T.card := by
        refine (Finset.card_bij (s := T) (t := S)
          (fun x hx ↦
            let α := x.2.1
            let β := x.2.2
            ⟨SkewMotzkinPath.archUD α.1 β.1, by
              have hx' := Finset.mem_sigma.mp hx
              have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
              have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
              have hβle : β.1.patternHeight [.up] ≤
                  (SkewMotzkinPath.archUD α.1 0).patternHeight [.up] := by
                rw [patternHeight_up_archUD_zero, hα, zero_add]
                exact hβ
              exact ⟨(SkewMotzkinPath.isDyck_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
                (isPatternHeightConstrained_archUD [.up] α.1 β.1).mpr
                  ⟨hβle, α.2.2, β.2.2⟩⟩⟩)
          ?_ ?_ ?_).symm
        · intro x hx
          rcases x with ⟨ab, ⟨α, β⟩⟩
          simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
            Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
          rcases hx with ⟨hab, ⟨hαs, hαh⟩, ⟨hβs, hβle⟩⟩
          have hP := ((patternHeight_up_archUD_eq_one_and_le_iff α.1 β.1).mpr ⟨hαh, hβle⟩).1
          simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            SkewMotzkinPath.semilength_archUD]
          exact ⟨by omega, hP⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases x₁ with ⟨ab₁, ⟨α₁, β₁⟩⟩
          rcases x₂ with ⟨ab₂, ⟨α₂, β₂⟩⟩
          simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
            Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
          exact archUD_sigma_inj (ℓ := fun P ↦ P.1.semilength)
            hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq)
        · intro P hP
          have hP' := Finset.mem_filter.mp hP
          have hP_semi : P.1.semilength = n := by simpa [S] using hP'.1
          have hP_h : P.1.patternHeight [.up] = 1 := hP'.2
          rcases (SkewMotzkinPath.isDyck_iff_firstReturn P.1).mp P.2.1 with
            h0 | ⟨α, β, hαd, hβd, hPeq⟩
          · rw [h0, SkewMotzkinPath.semilength_zero] at hP_semi
            exact absurd hP_semi.symm hn
          · have hcon : IsPatternHeightConstrained [.up] (SkewMotzkinPath.archUD α β) := by
              simpa [hPeq] using P.2.2
            rw [isPatternHeightConstrained_archUD] at hcon
            rcases hcon with ⟨hβle_arch, hαc, hβc⟩
            have hPh : (SkewMotzkinPath.archUD α β).patternHeight [.up] = 1 := by
              simpa [hPeq] using hP_h
            have hsplit := (patternHeight_up_archUD_eq_one_and_le_iff α β).mp ⟨hPh, hβle_arch⟩
            have hsemi_sum : α.semilength + β.semilength + 1 = n := by
              simpa [hPeq] using hP_semi
            refine ⟨⟨(α.semilength, β.semilength), (⟨α, ⟨hαd, hαc⟩⟩, ⟨β, ⟨hβd, hβc⟩⟩)⟩, ?_, ?_⟩
            · simp only [T, A, B, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
                Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
            · exact Subtype.ext hPeq.symm
      rw [← sum_antidiagonal_card_set (n - 1) A B] at hcard
      change S.card = _ at hcard
      change (((finite_dyckConstrainedPath [.up] n).toFinset).filter
        fun P ↦ P.1.patternHeight [.up] = 1).card = _ at hcard
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Nat.cast_mul, coeff_dyckConstrainedFiberSeries, Nat.sub_self]
      congr 1
      have hfn : dyckConstrainedFiberSeries R [.up] =
          statFiberSeries R (fun P : DyckConstrainedPath [.up] ↦ P.1.semilength)
            (finite_dyckConstrainedPath [.up]) (fun P ↦ P.1.patternHeight [.up]) :=
        funext (dyckConstrainedFiberSeries_def R [.up])
      rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]
  · exact isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries R [.up] k (by simpa using hk2)

/-- Over any commutative ring `R`, the height-`k` fiber series of `DyckConstrainedPath [.up]`
equals `heightConstrainedDyckSeries R`. -/
@[simp]
theorem dyckConstrainedFiberSeries_up_eq_heightConstrainedDyckSeries (R : Type*) [CommRing R] :
    dyckConstrainedFiberSeries R [.up] = heightConstrainedDyckSeries R :=
  eq_anchoredRecurrenceSol_of_isAnchoredMobiusRecurrence constantCoeff_X
    (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact dyckConstrainedFiberSeries_up_zero R)
    (isAnchoredMobiusRecurrence_zero_dyckConstrainedFiberSeries_up R)

/-- **Section 1 Motzkin enumeration theorem**: over any commutative ring `R`, the generating series
of height-constrained Dyck paths `dyckConstrainedSeries R [.up]` equals
`PowerSeries.motzkinSeries R`. -/
@[simp]
theorem dyckConstrainedSeries_up_eq_motzkinSeries (R : Type*) [CommRing R] :
    dyckConstrainedSeries R [.up] = motzkinSeries R :=
  (eq_motzkinSeries_of_heightConstrainedDyck
    (isAnchoredMobiusRecurrence_zero_dyckConstrainedFiberSeries_up R)
    (dyckConstrainedFiberSeries_up_zero R)
    (exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R [.up])).2

/-- Over `ℕ` (and any semiring `R`), the number of height-constrained Dyck paths of semilength `n`
equals the `n`-th Motzkin number `Nat.motzkin n` (OEIS A001006). -/
theorem coeff_dyckConstrainedSeries_up (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (dyckConstrainedSeries R [.up]) = (Nat.motzkin n : R) := by
  have hZ := congrArg (coeff n) (dyckConstrainedSeries_up_eq_motzkinSeries ℤ)
  rw [coeff_motzkinSeries, coeff_dyckConstrainedSeries] at hZ
  have hnat' : (finite_dyckConstrainedPath [.up] n).toFinset.card = Nat.motzkin n :=
    Int.ofNat.inj hZ
  rw [coeff_dyckConstrainedSeries, hnat']

end DyckMotzkinBenchmark

section SkewDyckRecurrence

private lemma card_skewDyckConstrained_eq_conv (π : List SkewMotzkinStep) {k n : ℕ}
    (hk : max (patternAmplitude π + 1) 2 ≤ k) (hn : n ≠ 0) :
    (((finite_skewDyckConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π = k).card =
      ∑ ab ∈ Finset.antidiagonal (n - 1),
        (((finite_skewDyckConstrainedPath π ab.1).toFinset).filter
          fun α ↦ α.1.patternHeight π = k - 1).card *
        (((finite_skewDyckConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ k).card +
      (((finite_skewDyckConstrainedPath π (n - 1)).toFinset).filter
        fun α ↦ α.1.patternHeight π = k - 1).card := by
  classical
  let A : ℕ → Finset (SkewDyckConstrainedPath π) := fun i ↦
    ((finite_skewDyckConstrainedPath π i).toFinset).filter fun α ↦ α.1.patternHeight π = k - 1
  let B : ℕ → Finset (SkewDyckConstrainedPath π) := fun j ↦
    ((finite_skewDyckConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ k
  let T : Finset ((Σ ab : ℕ × ℕ, SkewDyckConstrainedPath π × SkewDyckConstrainedPath π) ⊕
      SkewDyckConstrainedPath π) :=
    Finset.disjSum ((Finset.antidiagonal (n - 1)).sigma fun ab ↦ A ab.1 ×ˢ B ab.2) (A (n - 1))
  let S : Finset (SkewDyckConstrainedPath π) :=
    ((finite_skewDyckConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π = k
  have hTcard : T.card =
      ∑ ab ∈ Finset.antidiagonal (n - 1), (A ab.1).card * (B ab.2).card + (A (n - 1)).card := by
    rw [Finset.card_disjSum, sum_antidiagonal_card_set]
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
          exact ⟨(SkewMotzkinPath.isSkewDyck_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩,
            (isPatternHeightConstrained_archUD π α.1 β.1).mpr
              ⟨hβle, α.2.2, β.2.2⟩⟩⟩
      | Sum.inr α =>
        ⟨SkewMotzkinPath.archUL α.1 (SkewMotzkinPath.ne_zero_of_patternHeight_eq_sub_one
            (le_of_max_le_right hk)
            (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx)).2),
          ⟨(SkewMotzkinPath.isSkewDyck_archUL α.1 _).mpr α.2.1,
            (isPatternHeightConstrained_archUL π α.1 _).mpr α.2.2⟩⟩)
    ?_ ?_ ?_).symm
  · rintro (⟨ab, ⟨α, β⟩⟩ | α) hx
    · simp only [T, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαs, hαh⟩, ⟨hβs, hβle⟩⟩
      have hP : (SkewMotzkinPath.archUD α.1 β.1).patternHeight π = k :=
        ((SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mpr ⟨hαh, hβle⟩).1
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.semilength_archUD]
      exact ⟨by omega, hP⟩
    · simp only [T, A, Finset.inr_mem_disjSum, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hαs, hαh⟩
      have hαne : α.1 ≠ 0 := SkewMotzkinPath.ne_zero_of_patternHeight_eq_sub_one
        (le_of_max_le_right hk) hαh
      have hP : (SkewMotzkinPath.archUL α.1 hαne).patternHeight π = k :=
        (SkewMotzkinPath.patternHeight_archUL_eq_iff hαne hk).mpr hαh
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.semilength_archUL]
      exact ⟨by omega, hP⟩
  · rintro (⟨ab₁, ⟨α₁, β₁⟩⟩ | α₁) hx₁ (⟨ab₂, ⟨α₂, β₂⟩⟩ | α₂) hx₂ heq
    · simp only [T, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg Sum.inl (archUD_sigma_inj (ℓ := fun P ↦ P.1.semilength)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq); simp at hfr
    · have hfr := congrArg SkewMotzkinPath.firstReturnEquiv (congrArg Subtype.val heq)
      simp only [SkewMotzkinPath.firstReturnEquiv_archUL, Sum.inr.injEq, Sum.inl.injEq,
        Subtype.mk.injEq] at hfr
      have hα_sub : α₁ = α₂ := Subtype.ext hfr
      subst hα_sub; rfl
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_semi : P.1.semilength = n := by simpa [S] using hP'.1
    have hP_h : P.1.patternHeight π = k := hP'.2
    rcases (SkewMotzkinPath.isSkewDyck_iff_firstReturn P.1).mp P.2.1 with
      h0 | ⟨α, β, hαd, hβd, hPeq⟩ | ⟨α, hαne, hαd, hPeq⟩
    · rw [h0, SkewMotzkinPath.semilength_zero] at hP_semi
      exact absurd hP_semi.symm hn
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := by
        simpa [hPeq] using P.2.2
      rw [isPatternHeightConstrained_archUD] at hcon
      rcases hcon with ⟨hβle_arch, hαc, hβc⟩
      have hPh : (SkewMotzkinPath.archUD α β).patternHeight π = k := by
        simpa [hPeq] using hP_h
      have hsplit := (SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff hk).mp
        ⟨hPh, hβle_arch⟩
      have hsemi_sum : α.semilength + β.semilength + 1 = n := by
        simpa [hPeq] using hP_semi
      refine ⟨Sum.inl ⟨(α.semilength, β.semilength), (⟨α, ⟨hαd, hαc⟩⟩, ⟨β, ⟨hβd, hβc⟩⟩)⟩,
        ?_, ?_⟩
      · simp only [T, A, B, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hsplit.1⟩, ⟨trivial, hsplit.2⟩⟩
      · exact Subtype.ext hPeq.symm
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUL α hαne) := by
        simpa [hPeq] using P.2.2
      rw [isPatternHeightConstrained_archUL] at hcon
      have hPh : (SkewMotzkinPath.archUL α hαne).patternHeight π = k := by
        simpa [hPeq] using hP_h
      have hαh := (SkewMotzkinPath.patternHeight_archUL_eq_iff hαne hk).mp hPh
      have hsemi_sum : α.semilength + 1 = n := by
        simpa [hPeq] using hP_semi
      refine ⟨Sum.inr ⟨α, ⟨hαd, hcon⟩⟩, ?_, ?_⟩
      · simp only [T, A, Finset.inr_mem_disjSum, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq]
        exact ⟨by omega, hαh⟩
      · exact Subtype.ext hPeq.symm

/-- **Skew Dyck first-return recurrence** (Section 3.2): for every pattern `π` over any semiring
`R`, `skewDyckConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) X 1`, i.e., for `k ≥ max r_π 1 + 1`,
`A_k = X * A_{k - 1} * (1 + B_k)`. -/
theorem isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_general (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) :
    IsAnchoredMobiusRecurrence (max (patternAmplitude π) 1) X 1
      (skewDyckConstrainedFiberSeries R π) := by
  intro k hk
  have hk2 : max (patternAmplitude π + 1) 2 ≤ k := by omega
  ext n
  rw [mul_add, mul_one, map_add, coeff_X_mul_conv, coeff_skewDyckConstrainedFiberSeries]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    rw [coeff_zero_X_mul, add_zero]
    have hempty : ((finite_skewDyckConstrainedPath π 0).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP hPk
      have hsemi0 : P.1.semilength = 0 := by simpa using hP
      have hlen0 : P.1.length = 0 := by
        rw [← P.2.1.two_mul_semilength_eq_length, hsemi0]
      have hP0 : P.1 = 0 := (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen0
      rw [hP0, SkewMotzkinPath.patternHeight_zero] at hPk
      omega
    simp [hempty]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hn)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_succ_X_mul]
    rw [card_skewDyckConstrained_eq_conv π hk2 hn, Nat.cast_add, Nat.cast_sum, add_comm]
    congr 1
    · rw [coeff_skewDyckConstrainedFiberSeries, Nat.add_sub_cancel]
    · refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Nat.cast_mul, coeff_skewDyckConstrainedFiberSeries]
      congr 1
      have hfn : skewDyckConstrainedFiberSeries R π =
          statFiberSeries R (fun P : SkewDyckConstrainedPath π ↦ P.1.semilength)
            (finite_skewDyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
        funext (skewDyckConstrainedFiberSeries_def R π)
      rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-- **Skew Dyck first-return recurrence for positive-amplitude patterns**: whenever
`1 ≤ patternAmplitude π`, `skewDyckConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (patternAmplitude π) X 1`. -/
theorem isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    IsAnchoredMobiusRecurrence (patternAmplitude π) X 1
      (skewDyckConstrainedFiberSeries R π) := by
  simpa [max_eq_left hr] using
    isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_general R π

/-- **Skew Dyck first-return recurrence for nonempty skew-Dyck patterns**: for every nonempty
`flat`-free pattern `π`, `skewDyckConstrainedFiberSeries R π` satisfies
`IsAnchoredMobiusRecurrence (patternAmplitude π) X 1`. -/
theorem isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_of_flat_free (R : Type*)
    [Semiring R] {π : List SkewMotzkinStep} (hπ : π ≠ []) (hflat : ∀ s ∈ π, s ≠ .flat) :
    IsAnchoredMobiusRecurrence (patternAmplitude π) X 1
      (skewDyckConstrainedFiberSeries R π) :=
  isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries R
    (one_le_patternAmplitude_of_forall_ne_flat hπ hflat)

end SkewDyckRecurrence

end Papers.arxiv_2110_02831
