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

/-!
# Reversed-Complement Generating-Series Symmetry for Constrained Motzkin and Dyck Paths

This module proves the reversed-complement generating-series symmetry (`_\pi A(x) = {}_{C(\pi)}
A(x)`) for pattern-height constrained Motzkin and Dyck paths from Section 3.1 of Jean-Luc Baril
and Sergey Kirgizov, *Lattice paths with a first return decomposition constrained by the maximal
height of a pattern* (`arXiv:2110.02831v2`), under standard Lean axioms, together with concrete
genuine-carrier counterexamples to two intermediate subcases of the paper's bijective proof
argument.

## Mathematical overview

For any step word `π : List SkewMotzkinStep` and its reversed complement
`σ = reverseComplementWord π`:
1. If `π` contains `.left`, then `.left ∈ σ` as well; neither `π` nor `σ` ever occurs in a Motzkin
   or Dyck path, so every Motzkin or Dyck path satisfies Condition ($R$) with height `0` for both
   patterns.
2. If `π` avoids `.left` and `patternAmplitude π = 0`, every step of `π` is `.flat`, so
   `reverseComplementWord π = π` holds identically.
3. If `π` avoids `.left` and `r = patternAmplitude π ≥ 1`, then `patternAmplitude σ = r`:
   - At height `0`, `SkewMotzkinPath.reverseComplement` restricts to a size-preserving involution
     between `π`-avoiding paths and `σ`-avoiding paths, giving `A_0(σ) = A_0(π)`.
   - For `1 ≤ k < r`, both `A_k(σ)` and `A_k(π)` vanish.
   - At the sublevel `h ≤ r`, first-return decomposition splits nonempty constrained paths of
     pattern height at most `r` into ground-flat prefixes (for Motzkin paths), prime arches
     avoiding the pattern concatenated with height-`0` suffixes, and prime arches whose interior
     avoids the pattern while the full arch contains a ground-touching occurrence concatenated
     with arbitrary constrained suffixes of height at most `r`. Solving the resulting invertible
     linear equation in `ℤ⟦X⟧` yields `B_r(σ) = B_r(π)` and hence `A_r(σ) = A_r(π)`.
   - For `k ≥ r + 1`, uniqueness of solutions to `IsAnchoredMobiusRecurrence` in `ℤ⟦X⟧` extends
     `A_k(σ) = A_k(π)` to all `k : ℕ`, which transfers via finite-fiber cardinalities to any
     coefficient semiring `R` and stabilizes coefficientwise to `A(σ) = A(π)`.

## Main declarations

- **Height-fiber and total generating-series symmetry**:
  - `motzkinConstrainedFiberSeries_reverseComplementWord`,
    `dyckConstrainedFiberSeries_reverseComplementWord`: fiberwise invariance
    `A_k(reverseComplementWord π) = A_k(π)` over any semiring `R`.
  - `partialSeriesSum_motzkinConstrainedFiberSeries_reverseComplementWord`,
    `partialSeriesSum_dyckConstrainedFiberSeries_reverseComplementWord`: invariance of partial
    sums `B_k`.
  - `motzkinConstrainedSeries_reverseComplementWord`,
    `dyckConstrainedSeries_reverseComplementWord`: total generating-series symmetry
    `_\pi A(X) = {}_{C(\pi)} A(X)` for constrained Motzkin and Dyck paths over any semiring `R`.
  - `motzkinConstrainedSeries_duu_eq_ddu`, `dyckConstrainedSeries_duu_eq_ddu`,
    `motzkinConstrainedSeries_uf_eq_fd`, `motzkinConstrainedSeries_ufdd_eq_uufd`,
    `dyckConstrainedSeries_ufdd_eq_uufd`: pattern-pair specializations highlighted in Section 3.1.
- **Proof-step counterexamples on genuine `SkewMotzkinPath` carriers**:
  - `caseIMotzkinCounterexamplePath`, `case_i_reverseComplement_not_constrained`: Motzkin path
    `FUDF` for `π = FU` (`σ = DF`) refuting $\phi(P) = \mathcal{C}(P)$ in Case (i).
  - `caseIIMotzkinCounterexamplePath`, `case_ii_motzkin_reverseComplement_not_constrained`:
    Motzkin path `UDUDF` for `π = DU` (`σ = DU`) refuting $\phi(P) = \mathcal{C}(P)$ in Case (ii).
  - `caseIIDyckCounterexamplePath`, `case_ii_dyck_reverseComplement_not_constrained`: Dyck path
    `UDUUDDUD` for `π = UDU` (`σ = DUD`) refuting $\phi(P) = \mathcal{C}(P)$ in Case (ii).

## Source correspondence

- `arXiv:2110.02831v2`:
  - Section 3.1 (reversed-complement examples and Theorem ``, lines 484–558):
    `motzkinConstrainedFiberSeries_reverseComplementWord`,
    `dyckConstrainedFiberSeries_reverseComplementWord`,
    `motzkinConstrainedSeries_reverseComplementWord`,
    `dyckConstrainedSeries_reverseComplementWord`,
    `motzkinConstrainedSeries_duu_eq_ddu`, `dyckConstrainedSeries_duu_eq_ddu`,
    `motzkinConstrainedSeries_uf_eq_fd`, `motzkinConstrainedSeries_ufdd_eq_uufd`,
    `dyckConstrainedSeries_ufdd_eq_uufd`.

## Formalization Notes

- Theorem `` holds unconditionally as stated, and is proved in full via the prime-block
  first-return decomposition above. In the paper's bijective proof (lines 524–538), setting
  $\phi(P) = \mathcal{C}(P)$ directly when $P = F\alpha$ with $h_\pi(F) = 0 = h_\pi(\alpha)$
  (Case (i)) or when $P = U\alpha D\beta$ with $h_\pi(U\alpha D) = 0 = h_\pi(\beta)$ (first
  subcase of Case (ii)) need not land in $\mathcal{A}^{h_\sigma, \ge}$, because reversing $P$
  moves the straddling ground occurrence of $\sigma$ into the suffix of the first-return
  decomposition of $\mathcal{C}(P)$; this is witnessed on genuine Motzkin and Dyck paths by
  `case_i_reverseComplement_not_constrained`,
  `case_ii_motzkin_reverseComplement_not_constrained`, and
  `case_ii_dyck_reverseComplement_not_constrained`.
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### Degenerate pattern reductions (`L`-containing and amplitude-zero patterns) -/

private lemma append_flat_eq_cons_flat :
    ∀ {w : List SkewMotzkinStep}, (∀ s ∈ w, s = .flat) → w ++ [.flat] = .flat :: w
  | [], _ => rfl
  | s :: w, hw => by
    have hs : s = .flat := hw s List.mem_cons_self
    have hw' : ∀ t ∈ w, t = .flat := fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)
    rw [hs, List.cons_append, append_flat_eq_cons_flat hw']

private lemma reverseComplementWord_eq_self_of_forall_eq_flat :
    ∀ {π : List SkewMotzkinStep}, (∀ s ∈ π, s = .flat) → reverseComplementWord π = π
  | [], _ => rfl
  | s :: w, h => by
    have hs : s = .flat := h s List.mem_cons_self
    have hw : ∀ t ∈ w, t = .flat := fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    rw [reverseComplementWord_cons, hs, SkewMotzkinStep.complement_flat,
      reverseComplementWord_eq_self_of_forall_eq_flat hw, append_flat_eq_cons_flat hw]

private lemma reverseComplementWord_eq_self_of_amplitude_zero {π : List SkewMotzkinStep}
    (hr : patternAmplitude π = 0) :
    reverseComplementWord π = π :=
  reverseComplementWord_eq_self_of_forall_eq_flat ((patternAmplitude_eq_zero_iff π).mp hr)

private lemma not_infix_of_mem_left {π : List SkewMotzkinStep} (hl : SkewMotzkinStep.left ∈ π)
    {P : SkewMotzkinPath} (hP : P.IsMotzkin) :
    ¬ π <:+: P.toList := by
  rintro ⟨u, v, heq⟩
  have hmem : SkewMotzkinStep.left ∈ P.toList := by
    rw [← heq]
    exact List.mem_append_left v (List.mem_append_right u hl)
  exact hP .left hmem rfl

private lemma mem_left_reverseComplementWord_iff (π : List SkewMotzkinStep) :
    SkewMotzkinStep.left ∈ reverseComplementWord π ↔ SkewMotzkinStep.left ∈ π := by
  rw [mem_reverseComplementWord, SkewMotzkinStep.complement_left]

private lemma motzkinConstrainedFiberSeries_eq_of_mem_left (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hl : SkewMotzkinStep.left ∈ π) (k : ℕ) :
    motzkinConstrainedFiberSeries R (reverseComplementWord π) k =
      motzkinConstrainedFiberSeries R π k := by
  classical
  have hlσ : SkewMotzkinStep.left ∈ reverseComplementWord π :=
    (mem_left_reverseComplementWord_iff π).mpr hl
  ext n
  rw [coeff_motzkinConstrainedFiberSeries, coeff_motzkinConstrainedFiberSeries]
  congr 1
  refine Finset.card_bij
    (fun P _ ↦ ⟨P.1, P.2.1,
      isPatternHeightConstrained_of_not_infix (not_infix_of_mem_left hl P.2.1)⟩)
    (fun P hP ↦ ?_)
    (fun P₁ _ P₂ _ heq ↦ Subtype.ext (congrArg (fun Q ↦ Q.1) heq))
    (fun Q hQ ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
    rcases hP with ⟨hlen, hhk⟩
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (not_infix_of_mem_left hlσ P.2.1)]
      at hhk
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (not_infix_of_mem_left hl P.2.1)]
    exact ⟨hlen, hhk⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ
    rcases hQ with ⟨hlen, hhk⟩
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (not_infix_of_mem_left hl Q.2.1)]
      at hhk
    refine ⟨⟨Q.1, Q.2.1,
      isPatternHeightConstrained_of_not_infix (not_infix_of_mem_left hlσ Q.2.1)⟩, ?_,
      Subtype.ext rfl⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix (not_infix_of_mem_left hlσ Q.2.1)]
    exact ⟨hlen, hhk⟩

private lemma dyckConstrainedFiberSeries_eq_of_mem_left (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hl : SkewMotzkinStep.left ∈ π) (k : ℕ) :
    dyckConstrainedFiberSeries R (reverseComplementWord π) k =
      dyckConstrainedFiberSeries R π k := by
  classical
  have hlσ : SkewMotzkinStep.left ∈ reverseComplementWord π :=
    (mem_left_reverseComplementWord_iff π).mpr hl
  ext n
  rw [coeff_dyckConstrainedFiberSeries, coeff_dyckConstrainedFiberSeries]
  congr 1
  refine Finset.card_bij
    (fun P _ ↦ ⟨P.1, P.2.1,
      isPatternHeightConstrained_of_not_infix (not_infix_of_mem_left hl P.2.1.isMotzkin)⟩)
    (fun P hP ↦ ?_)
    (fun P₁ _ P₂ _ heq ↦ Subtype.ext (congrArg (fun Q ↦ Q.1) heq))
    (fun Q hQ ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
    rcases hP with ⟨hsemi, hhk⟩
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
      (not_infix_of_mem_left hlσ P.2.1.isMotzkin)] at hhk
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
      (not_infix_of_mem_left hl P.2.1.isMotzkin)]
    exact ⟨hsemi, hhk⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ
    rcases hQ with ⟨hsemi, hhk⟩
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
      (not_infix_of_mem_left hl Q.2.1.isMotzkin)] at hhk
    refine ⟨⟨Q.1, Q.2.1,
      isPatternHeightConstrained_of_not_infix (not_infix_of_mem_left hlσ Q.2.1.isMotzkin)⟩, ?_,
      Subtype.ext rfl⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
      (not_infix_of_mem_left hlσ Q.2.1.isMotzkin)]
    exact ⟨hsemi, hhk⟩

/-! ### Prime-block sublevel characterizations (`h_π ≤ r_π`) -/

private lemma flatCons_sublevel_amplitude_iff (π : List SkewMotzkinStep)
    (γ : SkewMotzkinPath) :
    IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) ∧
        (SkewMotzkinPath.flatCons γ).patternHeight π ≤ patternAmplitude π ↔
      IsPatternHeightConstrained π γ ∧ γ.patternHeight π = 0 := by
  constructor
  · rintro ⟨hcon, _⟩
    exact ((isPatternHeightConstrained_flatCons π γ).mp hcon).symm
  · rintro ⟨hγc, hγ0⟩
    have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) :=
      (isPatternHeightConstrained_flatCons π γ).mpr ⟨hγ0, hγc⟩
    exact ⟨hcon, patternHeight_flatCons_le_of_constrained hcon⟩

private lemma archUD_sublevel_amplitude_iff (π : List SkewMotzkinStep)
    (α β : SkewMotzkinPath) :
    IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) ∧
        (SkewMotzkinPath.archUD α β).patternHeight π ≤ patternAmplitude π ↔
      (¬ π <:+: (SkewMotzkinPath.archUD α 0).toList ∧
          IsPatternHeightConstrained π β ∧ β.patternHeight π = 0) ∨
        ((¬ π <:+: α.toList ∧ π <:+: (SkewMotzkinPath.archUD α 0).toList) ∧
          IsPatternHeightConstrained π β ∧ β.patternHeight π ≤ patternAmplitude π) := by
  have hcat : (SkewMotzkinPath.archUD α β).toList =
      (SkewMotzkinPath.archUD α 0).toList ++ β.toList := by simp
  rcases concat_patternHeight_aux hcat π with ⟨hA_le, hB_le, hall⟩
  constructor
  · rintro ⟨hcon, hle⟩
    rw [isPatternHeightConstrained_archUD] at hcon
    rcases hcon with ⟨hβ_arch, _, hβc⟩
    have hnoα : ¬ π <:+: α.toList := fun hinf ↦ by
      have hge := SkewMotzkinPath.patternAmplitude_add_one_le_patternHeight_archUD_zero hinf
      omega
    by_cases harch : π <:+: (SkewMotzkinPath.archUD α 0).toList
    · exact Or.inr ⟨⟨hnoα, harch⟩, hβc, hB_le.trans hle⟩
    · have h0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix harch
      exact Or.inl ⟨harch, hβc, by omega⟩
  · rintro (⟨hno_arch, hβc, hβ0⟩ | ⟨⟨hnoα, harch⟩, hβc, hβle⟩)
    · have hnoα : ¬ π <:+: α.toList := fun hinf ↦
        hno_arch (hinf.trans ⟨[.up], [.down], by simp⟩)
      have hαc : IsPatternHeightConstrained π α := isPatternHeightConstrained_of_not_infix hnoα
      have harch0 : (SkewMotzkinPath.archUD α 0).patternHeight π = 0 :=
        SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hno_arch
      refine ⟨(isPatternHeightConstrained_archUD π α β).mpr ⟨by omega, hαc, hβc⟩, ?_⟩
      rw [SkewMotzkinPath.patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hall i hi with h | h | h <;> omega
    · have hαc : IsPatternHeightConstrained π α := isPatternHeightConstrained_of_not_infix hnoα
      have harch_r : (SkewMotzkinPath.archUD α 0).patternHeight π = patternAmplitude π := by
        rw [SkewMotzkinPath.patternHeight_archUD_zero_of_not_infix hnoα,
          ite_eq_left_iff.mpr fun h ↦ absurd harch h]
      refine ⟨(isPatternHeightConstrained_archUD π α β).mpr ⟨by omega, hαc, hβc⟩, ?_⟩
      rw [SkewMotzkinPath.patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hall i hi with h | h | h <;> omega

/-! ### Prime-arch generating series and `reverseComplement` bijections -/

private noncomputable def dyckArchAvoidSeries (π : List SkewMotzkinStep) : ℤ⟦X⟧ :=
  mk fun m ↦
    ((((finite_dyckConstrainedPath π m).toFinset).filter
      fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ)

private lemma coeff_dyckArchAvoidSeries (π : List SkewMotzkinStep) (m : ℕ) :
    coeff m (dyckArchAvoidSeries π) =
      ((((finite_dyckConstrainedPath π m).toFinset).filter
        fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ) :=
  coeff_mk m _

private noncomputable def dyckArchOccSeries (π : List SkewMotzkinStep) : ℤ⟦X⟧ :=
  mk fun m ↦
    ((((finite_dyckConstrainedPath π m).toFinset).filter
      fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ)

private lemma coeff_dyckArchOccSeries (π : List SkewMotzkinStep) (m : ℕ) :
    coeff m (dyckArchOccSeries π) =
      ((((finite_dyckConstrainedPath π m).toFinset).filter
        fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ) :=
  coeff_mk m _

private noncomputable def motzkinArchAvoidSeries (π : List SkewMotzkinStep) : ℤ⟦X⟧ :=
  mk fun m ↦
    ((((finite_motzkinConstrainedPath π m).toFinset).filter
      fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ)

private lemma coeff_motzkinArchAvoidSeries (π : List SkewMotzkinStep) (m : ℕ) :
    coeff m (motzkinArchAvoidSeries π) =
      ((((finite_motzkinConstrainedPath π m).toFinset).filter
        fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ) :=
  coeff_mk m _

private noncomputable def motzkinArchOccSeries (π : List SkewMotzkinStep) : ℤ⟦X⟧ :=
  mk fun m ↦
    ((((finite_motzkinConstrainedPath π m).toFinset).filter
      fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ)

private lemma coeff_motzkinArchOccSeries (π : List SkewMotzkinStep) (m : ℕ) :
    coeff m (motzkinArchOccSeries π) =
      ((((finite_motzkinConstrainedPath π m).toFinset).filter
        fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card : ℤ) :=
  coeff_mk m _

private lemma infix_archUD_zero_reverseComplement_iff {α : SkewMotzkinPath} (hα : α.IsMotzkin)
    (π : List SkewMotzkinStep) :
    reverseComplementWord π <:+: (SkewMotzkinPath.archUD (α.reverseComplement hα) 0).toList ↔
      π <:+: (SkewMotzkinPath.archUD α 0).toList := by
  rw [← SkewMotzkinPath.reverseComplement_archUD_zero α hα,
    SkewMotzkinPath.infix_reverseComplement_iff]

private lemma infix_archUD_zero_reverseComplement_symm_iff {α : SkewMotzkinPath}
    (hα : α.IsMotzkin) (π : List SkewMotzkinStep) :
    π <:+: (SkewMotzkinPath.archUD (α.reverseComplement hα) 0).toList ↔
      reverseComplementWord π <:+: (SkewMotzkinPath.archUD α 0).toList := by
  simpa using infix_archUD_zero_reverseComplement_iff hα (reverseComplementWord π)

private lemma infix_reverseComplement_symm_iff {α : SkewMotzkinPath} (hα : α.IsMotzkin)
    (π : List SkewMotzkinStep) :
    π <:+: (α.reverseComplement hα).toList ↔ reverseComplementWord π <:+: α.toList := by
  simpa using SkewMotzkinPath.infix_reverseComplement_iff hα (π := reverseComplementWord π)

private lemma rc_inj_of_eq {P₁ P₂ : SkewMotzkinPath} (h₁ : P₁.IsMotzkin) (h₂ : P₂.IsMotzkin)
    (heq : P₁.reverseComplement h₁ = P₂.reverseComplement h₂) : P₁ = P₂ := by
  ext1
  have h := congrArg (fun Q : SkewMotzkinPath ↦ reverseComplementWord Q.toList) heq
  simpa using h

private lemma card_filter_dyck_eq_of_reverseComplement (σ π : List SkewMotzkinStep)
    (pσ pπ : SkewMotzkinPath → Prop) [DecidablePred pσ] [DecidablePred pπ]
    (hnoσ : ∀ P : SkewMotzkinPath, P.IsMotzkin → pσ P → ¬ σ <:+: P.toList)
    (hnoπ : ∀ P : SkewMotzkinPath, P.IsMotzkin → pπ P → ¬ π <:+: P.toList)
    (hiff : ∀ (P : SkewMotzkinPath) (hP : P.IsMotzkin), pσ P ↔ pπ (P.reverseComplement hP))
    (n : ℕ) :
    (((finite_dyckConstrainedPath σ n).toFinset).filter (fun P ↦ pσ P.1)).card =
      (((finite_dyckConstrainedPath π n).toFinset).filter (fun P ↦ pπ P.1)).card := by
  refine Finset.card_bij
    (fun P hP ↦
      have hpπ : pπ (P.1.reverseComplement P.2.1.isMotzkin) :=
        (hiff P.1 P.2.1.isMotzkin).mp (Finset.mem_filter.mp hP).2
      ⟨P.1.reverseComplement P.2.1.isMotzkin,
        (SkewMotzkinPath.isDyck_reverseComplement P.1 P.2.1.isMotzkin).mpr P.2.1,
        isPatternHeightConstrained_of_not_infix
          (hnoπ _ (P.1.isMotzkin_reverseComplement P.2.1.isMotzkin) hpπ)⟩)
    (fun P hP ↦ ?_)
    (fun P₁ _ P₂ _ heq ↦ Subtype.ext
      (rc_inj_of_eq P₁.2.1.isMotzkin P₂.2.1.isMotzkin (congrArg Subtype.val heq)))
    (fun Q hQ ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      SkewMotzkinPath.semilength_reverseComplement] at hP ⊢
    exact ⟨hP.1, (hiff P.1 P.2.1.isMotzkin).mp hP.2⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ
    let P₀ := Q.1.reverseComplement Q.2.1.isMotzkin
    have hP₀m : P₀.IsMotzkin := Q.1.isMotzkin_reverseComplement Q.2.1.isMotzkin
    have hrc₀ : P₀.reverseComplement hP₀m = Q.1 :=
      SkewMotzkinPath.reverseComplement_reverseComplement Q.1 Q.2.1.isMotzkin
    have hpσ : pσ P₀ := (hiff P₀ hP₀m).mpr (hrc₀.symm ▸ hQ.2)
    refine ⟨⟨P₀, (SkewMotzkinPath.isDyck_reverseComplement Q.1 Q.2.1.isMotzkin).mpr Q.2.1,
      isPatternHeightConstrained_of_not_infix (hnoσ P₀ hP₀m hpσ)⟩, ?_, Subtype.ext hrc₀⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨by simpa [P₀] using hQ.1, hpσ⟩

private lemma card_filter_motzkin_eq_of_reverseComplement (σ π : List SkewMotzkinStep)
    (pσ pπ : SkewMotzkinPath → Prop) [DecidablePred pσ] [DecidablePred pπ]
    (hnoσ : ∀ P : SkewMotzkinPath, P.IsMotzkin → pσ P → ¬ σ <:+: P.toList)
    (hnoπ : ∀ P : SkewMotzkinPath, P.IsMotzkin → pπ P → ¬ π <:+: P.toList)
    (hiff : ∀ (P : SkewMotzkinPath) (hP : P.IsMotzkin), pσ P ↔ pπ (P.reverseComplement hP))
    (n : ℕ) :
    (((finite_motzkinConstrainedPath σ n).toFinset).filter (fun P ↦ pσ P.1)).card =
      (((finite_motzkinConstrainedPath π n).toFinset).filter (fun P ↦ pπ P.1)).card := by
  refine Finset.card_bij
    (fun P hP ↦
      have hpπ : pπ (P.1.reverseComplement P.2.1) :=
        (hiff P.1 P.2.1).mp (Finset.mem_filter.mp hP).2
      ⟨P.1.reverseComplement P.2.1, P.1.isMotzkin_reverseComplement P.2.1,
        isPatternHeightConstrained_of_not_infix
          (hnoπ _ (P.1.isMotzkin_reverseComplement P.2.1) hpπ)⟩)
    (fun P hP ↦ ?_)
    (fun P₁ _ P₂ _ heq ↦ Subtype.ext
      (rc_inj_of_eq P₁.2.1 P₂.2.1 (congrArg Subtype.val heq)))
    (fun Q hQ ↦ ?_)
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      SkewMotzkinPath.length_reverseComplement] at hP ⊢
    exact ⟨hP.1, (hiff P.1 P.2.1).mp hP.2⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ
    let P₀ := Q.1.reverseComplement Q.2.1
    have hP₀m : P₀.IsMotzkin := Q.1.isMotzkin_reverseComplement Q.2.1
    have hrc₀ : P₀.reverseComplement hP₀m = Q.1 :=
      SkewMotzkinPath.reverseComplement_reverseComplement Q.1 Q.2.1
    have hpσ : pσ P₀ := (hiff P₀ hP₀m).mpr (hrc₀.symm ▸ hQ.2)
    refine ⟨⟨P₀, hP₀m,
      isPatternHeightConstrained_of_not_infix (hnoσ P₀ hP₀m hpσ)⟩, ?_, Subtype.ext hrc₀⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨by simpa [P₀] using hQ.1, hpσ⟩

private lemma dyckArchAvoidSeries_reverseComplementWord (π : List SkewMotzkinStep) :
    dyckArchAvoidSeries (reverseComplementWord π) = dyckArchAvoidSeries π := by
  classical
  ext m
  rw [coeff_dyckArchAvoidSeries, coeff_dyckArchAvoidSeries]
  congr 1
  exact card_filter_dyck_eq_of_reverseComplement (reverseComplementWord π) π
    (fun α ↦ ¬ reverseComplementWord π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun _ _ h hinf ↦ h (hinf.trans ⟨[.up], [.down], by simp⟩))
    (fun _ _ h hinf ↦ h (hinf.trans ⟨[.up], [.down], by simp⟩))
    (fun _ hP ↦ not_congr (infix_archUD_zero_reverseComplement_symm_iff hP π).symm) m

private lemma dyckArchOccSeries_reverseComplementWord (π : List SkewMotzkinStep) :
    dyckArchOccSeries (reverseComplementWord π) = dyckArchOccSeries π := by
  classical
  ext m
  rw [coeff_dyckArchOccSeries, coeff_dyckArchOccSeries]
  congr 1
  exact card_filter_dyck_eq_of_reverseComplement (reverseComplementWord π) π
    (fun α ↦ ¬ reverseComplementWord π <:+: α.toList ∧
      reverseComplementWord π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun α ↦ ¬ π <:+: α.toList ∧ π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun _ _ h ↦ h.1) (fun _ _ h ↦ h.1)
    (fun _ hP ↦ and_congr (not_congr (infix_reverseComplement_symm_iff hP π).symm)
      (infix_archUD_zero_reverseComplement_symm_iff hP π).symm) m

private lemma motzkinArchAvoidSeries_reverseComplementWord (π : List SkewMotzkinStep) :
    motzkinArchAvoidSeries (reverseComplementWord π) = motzkinArchAvoidSeries π := by
  classical
  ext m
  rw [coeff_motzkinArchAvoidSeries, coeff_motzkinArchAvoidSeries]
  congr 1
  exact card_filter_motzkin_eq_of_reverseComplement (reverseComplementWord π) π
    (fun α ↦ ¬ reverseComplementWord π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun _ _ h hinf ↦ h (hinf.trans ⟨[.up], [.down], by simp⟩))
    (fun _ _ h hinf ↦ h (hinf.trans ⟨[.up], [.down], by simp⟩))
    (fun _ hP ↦ not_congr (infix_archUD_zero_reverseComplement_symm_iff hP π).symm) m

private lemma motzkinArchOccSeries_reverseComplementWord (π : List SkewMotzkinStep) :
    motzkinArchOccSeries (reverseComplementWord π) = motzkinArchOccSeries π := by
  classical
  ext m
  rw [coeff_motzkinArchOccSeries, coeff_motzkinArchOccSeries]
  congr 1
  exact card_filter_motzkin_eq_of_reverseComplement (reverseComplementWord π) π
    (fun α ↦ ¬ reverseComplementWord π <:+: α.toList ∧
      reverseComplementWord π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun α ↦ ¬ π <:+: α.toList ∧ π <:+: (SkewMotzkinPath.archUD α 0).toList)
    (fun _ _ h ↦ h.1) (fun _ _ h ↦ h.1)
    (fun _ hP ↦ and_congr (not_congr (infix_reverseComplement_symm_iff hP π).symm)
      (infix_archUD_zero_reverseComplement_symm_iff hP π).symm) m

/-! ### Height-`0` fiber symmetry for positive-amplitude `L`-free patterns -/

private lemma dyckConstrainedFiberSeries_zero_rc_of_one_le {π : List SkewMotzkinStep}
    (hπ : ∀ s ∈ π, s ≠ .left) (hr : 1 ≤ patternAmplitude π) :
    dyckConstrainedFiberSeries ℤ (reverseComplementWord π) 0 =
      dyckConstrainedFiberSeries ℤ π 0 := by
  classical
  have hrσ : 1 ≤ patternAmplitude (reverseComplementWord π) := by
    rw [patternAmplitude_reverseComplementWord hπ]; exact hr
  ext n
  rw [coeff_dyckConstrainedFiberSeries, coeff_dyckConstrainedFiberSeries]
  congr 1
  have hfσ : ((finite_dyckConstrainedPath (reverseComplementWord π) n).toFinset).filter
      (fun P ↦ P.1.patternHeight (reverseComplementWord π) = 0) =
      ((finite_dyckConstrainedPath (reverseComplementWord π) n).toFinset).filter
      (fun P ↦ ¬ reverseComplementWord π <:+: P.1.toList) :=
    Finset.filter_congr fun P _ ↦ SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hrσ
  have hfπ : ((finite_dyckConstrainedPath π n).toFinset).filter
      (fun P ↦ P.1.patternHeight π = 0) =
      ((finite_dyckConstrainedPath π n).toFinset).filter (fun P ↦ ¬ π <:+: P.1.toList) :=
    Finset.filter_congr fun P _ ↦ SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr
  rw [hfσ, hfπ]
  exact card_filter_dyck_eq_of_reverseComplement (reverseComplementWord π) π
    (fun P ↦ ¬ reverseComplementWord π <:+: P.toList) (fun P ↦ ¬ π <:+: P.toList)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h)
    (fun _ hP ↦ not_congr (infix_reverseComplement_symm_iff hP π).symm) n

private lemma motzkinConstrainedFiberSeries_zero_rc_of_one_le {π : List SkewMotzkinStep}
    (hπ : ∀ s ∈ π, s ≠ .left) (hr : 1 ≤ patternAmplitude π) :
    motzkinConstrainedFiberSeries ℤ (reverseComplementWord π) 0 =
      motzkinConstrainedFiberSeries ℤ π 0 := by
  classical
  have hrσ : 1 ≤ patternAmplitude (reverseComplementWord π) := by
    rw [patternAmplitude_reverseComplementWord hπ]; exact hr
  ext n
  rw [coeff_motzkinConstrainedFiberSeries, coeff_motzkinConstrainedFiberSeries]
  congr 1
  have hfσ : ((finite_motzkinConstrainedPath (reverseComplementWord π) n).toFinset).filter
      (fun P ↦ P.1.patternHeight (reverseComplementWord π) = 0) =
      ((finite_motzkinConstrainedPath (reverseComplementWord π) n).toFinset).filter
      (fun P ↦ ¬ reverseComplementWord π <:+: P.1.toList) :=
    Finset.filter_congr fun P _ ↦ SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hrσ
  have hfπ : ((finite_motzkinConstrainedPath π n).toFinset).filter
      (fun P ↦ P.1.patternHeight π = 0) =
      ((finite_motzkinConstrainedPath π n).toFinset).filter (fun P ↦ ¬ π <:+: P.1.toList) :=
    Finset.filter_congr fun P _ ↦ SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr
  rw [hfσ, hfπ]
  exact card_filter_motzkin_eq_of_reverseComplement (reverseComplementWord π) π
    (fun P ↦ ¬ reverseComplementWord π <:+: P.toList) (fun P ↦ ¬ π <:+: P.toList)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h)
    (fun _ hP ↦ not_congr (infix_reverseComplement_symm_iff hP π).symm) n

/-! ### Exact first-return functional equations at the amplitude sublevel `h_π ≤ r_π` -/

private lemma archUD_sigma_inj_local {S : SkewMotzkinPath → Prop}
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

private lemma card_dyck_sublevel_amplitude (π : List SkewMotzkinStep) {n : ℕ} (hn : n ≠ 0) :
    (((finite_dyckConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π ≤ patternAmplitude π).card =
      ∑ ab ∈ Finset.antidiagonal (n - 1),
        (((finite_dyckConstrainedPath π ab.1).toFinset).filter
          fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card *
        (((finite_dyckConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π = 0).card +
      ∑ ab ∈ Finset.antidiagonal (n - 1),
        (((finite_dyckConstrainedPath π ab.1).toFinset).filter
          fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card *
        (((finite_dyckConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ patternAmplitude π).card := by
  classical
  let r := patternAmplitude π
  let A_av : ℕ → Finset (DyckConstrainedPath π) := fun i ↦
    ((finite_dyckConstrainedPath π i).toFinset).filter
      fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList
  let C_0 : ℕ → Finset (DyckConstrainedPath π) := fun j ↦
    ((finite_dyckConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π = 0
  let A_occ : ℕ → Finset (DyckConstrainedPath π) := fun i ↦
    ((finite_dyckConstrainedPath π i).toFinset).filter
      fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList
  let C_le : ℕ → Finset (DyckConstrainedPath π) := fun j ↦
    ((finite_dyckConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ r
  let T₁ : Finset (Σ ab : ℕ × ℕ, DyckConstrainedPath π × DyckConstrainedPath π) :=
    (Finset.antidiagonal (n - 1)).sigma fun ab ↦ A_av ab.1 ×ˢ C_0 ab.2
  let T₂ : Finset (Σ ab : ℕ × ℕ, DyckConstrainedPath π × DyckConstrainedPath π) :=
    (Finset.antidiagonal (n - 1)).sigma fun ab ↦ A_occ ab.1 ×ˢ C_le ab.2
  let T := Finset.disjSum T₁ T₂
  let S : Finset (DyckConstrainedPath π) :=
    ((finite_dyckConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π ≤ r
  rw [sum_antidiagonal_card_set (n - 1) A_av C_0, sum_antidiagonal_card_set (n - 1) A_occ C_le,
    ← Finset.card_disjSum]
  change S.card = T.card
  refine (Finset.card_bij (s := T) (t := S)
    (fun x hx ↦ match x with
      | Sum.inl ⟨_, (α, β)⟩ =>
        ⟨SkewMotzkinPath.archUD α.1 β.1,
          (SkewMotzkinPath.isDyck_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩, by
            have hx' := Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp hx)
            have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
            have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
            exact ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr
              (Or.inl ⟨hα, β.2.2, hβ⟩)).1⟩
      | Sum.inr ⟨_, (α, β)⟩ =>
        ⟨SkewMotzkinPath.archUD α.1 β.1,
          (SkewMotzkinPath.isDyck_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩, by
            have hx' := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hx)
            have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
            have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
            exact ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr
              (Or.inr ⟨hα, β.2.2, hβ⟩)).1⟩)
    ?_ ?_ ?_).symm
  · rintro (⟨ab, α, β⟩ | ⟨ab, α, β⟩) hx
    · simp only [T, T₁, A_av, C_0, Finset.inl_mem_disjSum, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαs, hα⟩, ⟨hβs, hβ⟩⟩
      have hle := ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr (Or.inl ⟨hα, β.2.2, hβ⟩)).2
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.semilength_archUD]
      exact ⟨by omega, hle⟩
    · simp only [T, T₂, A_occ, C_le, Finset.inr_mem_disjSum, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαs, hα⟩, ⟨hβs, hβ⟩⟩
      have hle := ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr (Or.inr ⟨hα, β.2.2, hβ⟩)).2
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.semilength_archUD]
      exact ⟨by omega, hle⟩
  · rintro (⟨ab₁, α₁, β₁⟩ | ⟨ab₁, α₁, β₁⟩) hx₁ (⟨ab₂, α₂, β₂⟩ | ⟨ab₂, α₂, β₂⟩) hx₂ heq
    · simp only [T, T₁, A_av, C_0, Finset.inl_mem_disjSum, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg Sum.inl (archUD_sigma_inj_local (fun P ↦ P.1.semilength)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
    · simp only [T, T₁, T₂, A_av, A_occ, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx₁ hx₂
      have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp only [SkewMotzkinPath.firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hfr
      exact absurd (hfr.1 ▸ hx₂.2.1.2.2) hx₁.2.1.2
    · simp only [T, T₁, T₂, A_av, A_occ, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx₁ hx₂
      have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp only [SkewMotzkinPath.firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hfr
      exact absurd (hfr.1 ▸ hx₁.2.1.2.2) hx₂.2.1.2
    · simp only [T, T₂, A_occ, C_le, Finset.inr_mem_disjSum, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg Sum.inr (archUD_sigma_inj_local (fun P ↦ P.1.semilength)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_semi : P.1.semilength = n := by simpa [S] using hP'.1
    have hP_le : P.1.patternHeight π ≤ r := hP'.2
    rcases (SkewMotzkinPath.isDyck_iff_firstReturn P.1).mp P.2.1 with
      h0 | ⟨α, β, hαd, hβd, hPeq⟩
    · rw [h0, SkewMotzkinPath.semilength_zero] at hP_semi
      exact absurd hP_semi.symm hn
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := by
        simpa [hPeq] using P.2.2
      have hαc : IsPatternHeightConstrained π α :=
        ((isPatternHeightConstrained_archUD π α β).mp hcon).2.1
      have hle' : (SkewMotzkinPath.archUD α β).patternHeight π ≤ r := by
        simpa [hPeq] using hP_le
      have hsemi_sum : α.semilength + β.semilength + 1 = n := by
        simpa [hPeq] using hP_semi
      rcases (archUD_sublevel_amplitude_iff π α β).mp ⟨hcon, hle'⟩ with
        ⟨hno_arch, hβc, hβ0⟩ | ⟨hocc, hβc, hβle⟩
      · refine ⟨Sum.inl ⟨(α.semilength, β.semilength),
          (⟨α, hαd, hαc⟩, ⟨β, hβd, hβc⟩)⟩, ?_, Subtype.ext hPeq.symm⟩
        simp only [T, T₁, A_av, C_0, Finset.inl_mem_disjSum, Finset.mem_sigma,
          Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hno_arch⟩, ⟨trivial, hβ0⟩⟩
      · refine ⟨Sum.inr ⟨(α.semilength, β.semilength),
          (⟨α, hαd, hαc⟩, ⟨β, hβd, hβc⟩)⟩, ?_, Subtype.ext hPeq.symm⟩
        simp only [T, T₂, A_occ, C_le, Finset.inr_mem_disjSum, Finset.mem_sigma,
          Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hocc⟩, ⟨trivial, hβle⟩⟩

private lemma partialSeriesSum_dyck_amplitude_eq (π : List SkewMotzkinStep) :
    (1 - X * dyckArchOccSeries π) *
        partialSeriesSum (dyckConstrainedFiberSeries ℤ π) (patternAmplitude π) =
      1 + X * dyckArchAvoidSeries π * dyckConstrainedFiberSeries ℤ π 0 := by
  have hfn : dyckConstrainedFiberSeries ℤ π =
      statFiberSeries ℤ (fun P : DyckConstrainedPath π ↦ P.1.semilength)
        (finite_dyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
    funext (dyckConstrainedFiberSeries_def ℤ π)
  suffices h : partialSeriesSum (dyckConstrainedFiberSeries ℤ π) (patternAmplitude π) =
      1 + X * dyckArchAvoidSeries π * dyckConstrainedFiberSeries ℤ π 0 +
        X * dyckArchOccSeries π *
          partialSeriesSum (dyckConstrainedFiberSeries ℤ π) (patternAmplitude π) by
    linear_combination h
  ext n
  rw [map_add, map_add, coeff_one, coeff_X_mul_conv, coeff_X_mul_conv]
  conv_lhs => rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, add_zero]
    refine Nat.cast_eq_one.mpr ?_
    rw [Finset.card_eq_one]
    refine ⟨⟨0, SkewMotzkinPath.isDyck_zero, isPatternHeightConstrained_zero π⟩, ?_⟩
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
      exact ⟨rfl, by rw [SkewMotzkinPath.patternHeight_zero]; exact Nat.zero_le _⟩
  · simp only [hn, ↓reduceIte, zero_add]
    rw [card_dyck_sublevel_amplitude π hn, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Nat.cast_mul, coeff_dyckArchAvoidSeries, coeff_dyckConstrainedFiberSeries]
    · refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Nat.cast_mul, coeff_dyckArchOccSeries, hfn,
        coeff_partialSeriesSum_statFiberSeries_eq_card_le]

private lemma card_motzkin_sublevel_amplitude (π : List SkewMotzkinStep) {n : ℕ} (hn : 2 ≤ n) :
    (((finite_motzkinConstrainedPath π n).toFinset).filter
        fun P ↦ P.1.patternHeight π ≤ patternAmplitude π).card =
      (((finite_motzkinConstrainedPath π (n - 1)).toFinset).filter
        fun γ ↦ γ.1.patternHeight π = 0).card +
      ∑ ab ∈ Finset.antidiagonal (n - 2),
        (((finite_motzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card *
        (((finite_motzkinConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π = 0).card +
      ∑ ab ∈ Finset.antidiagonal (n - 2),
        (((finite_motzkinConstrainedPath π ab.1).toFinset).filter
          fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList).card *
        (((finite_motzkinConstrainedPath π ab.2).toFinset).filter
          fun β ↦ β.1.patternHeight π ≤ patternAmplitude π).card := by
  classical
  let r := patternAmplitude π
  let C_0 : ℕ → Finset (MotzkinConstrainedPath π) := fun j ↦
    ((finite_motzkinConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π = 0
  let A_av : ℕ → Finset (MotzkinConstrainedPath π) := fun i ↦
    ((finite_motzkinConstrainedPath π i).toFinset).filter
      fun α ↦ ¬ π <:+: (SkewMotzkinPath.archUD α.1 0).toList
  let A_occ : ℕ → Finset (MotzkinConstrainedPath π) := fun i ↦
    ((finite_motzkinConstrainedPath π i).toFinset).filter
      fun α ↦ ¬ π <:+: α.1.toList ∧ π <:+: (SkewMotzkinPath.archUD α.1 0).toList
  let C_le : ℕ → Finset (MotzkinConstrainedPath π) := fun j ↦
    ((finite_motzkinConstrainedPath π j).toFinset).filter fun β ↦ β.1.patternHeight π ≤ r
  let T₀ : Finset (MotzkinConstrainedPath π) := C_0 (n - 1)
  let T₁ : Finset (Σ ab : ℕ × ℕ, MotzkinConstrainedPath π × MotzkinConstrainedPath π) :=
    (Finset.antidiagonal (n - 2)).sigma fun ab ↦ A_av ab.1 ×ˢ C_0 ab.2
  let T₂ : Finset (Σ ab : ℕ × ℕ, MotzkinConstrainedPath π × MotzkinConstrainedPath π) :=
    (Finset.antidiagonal (n - 2)).sigma fun ab ↦ A_occ ab.1 ×ˢ C_le ab.2
  let T := Finset.disjSum T₀ (Finset.disjSum T₁ T₂)
  let S : Finset (MotzkinConstrainedPath π) :=
    ((finite_motzkinConstrainedPath π n).toFinset).filter fun P ↦ P.1.patternHeight π ≤ r
  have hTcard : T.card = (C_0 (n - 1)).card +
      ∑ ab ∈ Finset.antidiagonal (n - 2), (A_av ab.1).card * (C_0 ab.2).card +
      ∑ ab ∈ Finset.antidiagonal (n - 2), (A_occ ab.1).card * (C_le ab.2).card := by
    rw [Finset.card_disjSum, Finset.card_disjSum, sum_antidiagonal_card_set (n - 2) A_av C_0,
      sum_antidiagonal_card_set (n - 2) A_occ C_le, add_assoc]
  rw [← hTcard]
  change S.card = T.card
  refine (Finset.card_bij (s := T) (t := S)
    (fun x hx ↦ match x with
      | Sum.inl γ =>
        ⟨SkewMotzkinPath.flatCons γ.1, (SkewMotzkinPath.isMotzkin_flatCons γ.1).mpr γ.2.1, by
          have hγ0 := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx)).2
          exact ((flatCons_sublevel_amplitude_iff π γ.1).mpr ⟨γ.2.2, hγ0⟩).1⟩
      | Sum.inr (Sum.inl ⟨_, (α, β)⟩) =>
        ⟨SkewMotzkinPath.archUD α.1 β.1,
          (SkewMotzkinPath.isMotzkin_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩, by
            have hx' := Finset.mem_sigma.mp
              (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx))
            have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
            have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
            exact ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr
              (Or.inl ⟨hα, β.2.2, hβ⟩)).1⟩
      | Sum.inr (Sum.inr ⟨_, (α, β)⟩) =>
        ⟨SkewMotzkinPath.archUD α.1 β.1,
          (SkewMotzkinPath.isMotzkin_archUD α.1 β.1).mpr ⟨α.2.1, β.2.1⟩, by
            have hx' := Finset.mem_sigma.mp
              (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hx))
            have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).1).2
            have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx'.2).2).2
            exact ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr
              (Or.inr ⟨hα, β.2.2, hβ⟩)).1⟩)
    ?_ ?_ ?_).symm
  · rintro (γ | (⟨ab, α, β⟩ | ⟨ab, α, β⟩)) hx
    · simp only [T, T₀, C_0, Finset.inl_mem_disjSum, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx
      have hle := ((flatCons_sublevel_amplitude_iff π γ.1).mpr ⟨γ.2.2, hx.2⟩).2
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_flatCons]
      exact ⟨by omega, hle⟩
    · simp only [T, T₁, A_av, C_0, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
        Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαs, hα⟩, ⟨hβs, hβ⟩⟩
      have hle := ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr (Or.inl ⟨hα, β.2.2, hβ⟩)).2
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_archUD]
      exact ⟨by omega, hle⟩
    · simp only [T, T₂, A_occ, C_le, Finset.inr_mem_disjSum, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨hab, ⟨hαs, hα⟩, ⟨hβs, hβ⟩⟩
      have hle := ((archUD_sublevel_amplitude_iff π α.1 β.1).mpr (Or.inr ⟨hα, β.2.2, hβ⟩)).2
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        SkewMotzkinPath.length_archUD]
      exact ⟨by omega, hle⟩
  · rintro (γ₁ | (⟨ab₁, α₁, β₁⟩ | ⟨ab₁, α₁, β₁⟩)) hx₁
      (γ₂ | (⟨ab₂, α₂, β₂⟩ | ⟨ab₂, α₂, β₂⟩)) hx₂ heq
    · have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp only [SkewMotzkinPath.firstReturnEquiv_flatCons, Sum.inr.injEq, Sum.inl.injEq] at hfr
      exact congrArg Sum.inl (Subtype.ext hfr)
    · have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp [SkewMotzkinPath.firstReturnEquiv_flatCons, SkewMotzkinPath.firstReturnEquiv_archUD]
        at hfr
    · have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp [SkewMotzkinPath.firstReturnEquiv_flatCons, SkewMotzkinPath.firstReturnEquiv_archUD]
        at hfr
    · have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp [SkewMotzkinPath.firstReturnEquiv_flatCons, SkewMotzkinPath.firstReturnEquiv_archUD]
        at hfr
    · simp only [T, T₁, A_av, C_0, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
        Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg (Sum.inr ∘ Sum.inl) (archUD_sigma_inj_local (fun P ↦ P.1.length)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
    · simp only [T, T₁, T₂, A_av, A_occ, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
        Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx₁ hx₂
      have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp only [SkewMotzkinPath.firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hfr
      exact absurd (hfr.1 ▸ hx₂.2.1.2.2) hx₁.2.1.2
    · have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp [SkewMotzkinPath.firstReturnEquiv_flatCons, SkewMotzkinPath.firstReturnEquiv_archUD]
        at hfr
    · simp only [T, T₁, T₂, A_av, A_occ, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
        Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx₁ hx₂
      have hfr := congrArg (fun P ↦ SkewMotzkinPath.firstReturnEquiv P.1) heq
      simp only [SkewMotzkinPath.firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hfr
      exact absurd (hfr.1 ▸ hx₁.2.1.2.2) hx₂.2.1.2
    · simp only [T, T₂, A_occ, C_le, Finset.inr_mem_disjSum, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact congrArg (Sum.inr ∘ Sum.inr) (archUD_sigma_inj_local (fun P ↦ P.1.length)
        hx₁.2.1.1 hx₁.2.2.1 hx₂.2.1.1 hx₂.2.2.1 (congrArg Subtype.val heq))
  · intro P hP
    have hP' := Finset.mem_filter.mp hP
    have hP_len : P.1.length = n := by simpa [S] using hP'.1
    have hP_le : P.1.patternHeight π ≤ r := hP'.2
    rcases (SkewMotzkinPath.isMotzkin_iff_firstReturn P.1).mp P.2.1 with
      h0 | ⟨γ, hγm, hPeq⟩ | ⟨α, β, hαm, hβm, hPeq⟩
    · rw [h0, SkewMotzkinPath.length_zero] at hP_len
      omega
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.flatCons γ) := by
        simpa [hPeq] using P.2.2
      have hle' : (SkewMotzkinPath.flatCons γ).patternHeight π ≤ r := by
        simpa [hPeq] using hP_le
      rcases (flatCons_sublevel_amplitude_iff π γ).mp ⟨hcon, hle'⟩ with ⟨hγc, hγ0⟩
      have hlen_γ : γ.length + 1 = n := by simpa [hPeq] using hP_len
      refine ⟨Sum.inl ⟨γ, hγm, hγc⟩, ?_, Subtype.ext hPeq.symm⟩
      simp only [T, T₀, C_0, Finset.inl_mem_disjSum, Finset.mem_filter,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨by omega, hγ0⟩
    · have hcon : IsPatternHeightConstrained π (SkewMotzkinPath.archUD α β) := by
        simpa [hPeq] using P.2.2
      have hαc : IsPatternHeightConstrained π α :=
        ((isPatternHeightConstrained_archUD π α β).mp hcon).2.1
      have hle' : (SkewMotzkinPath.archUD α β).patternHeight π ≤ r := by
        simpa [hPeq] using hP_le
      have hlen_sum : α.length + β.length + 2 = n := by simpa [hPeq] using hP_len
      rcases (archUD_sublevel_amplitude_iff π α β).mp ⟨hcon, hle'⟩ with
        ⟨hno_arch, hβc, hβ0⟩ | ⟨hocc, hβc, hβle⟩
      · refine ⟨Sum.inr (Sum.inl ⟨(α.length, β.length),
          (⟨α, hαm, hαc⟩, ⟨β, hβm, hβc⟩)⟩), ?_, Subtype.ext hPeq.symm⟩
        simp only [T, T₁, A_av, C_0, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
          Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hno_arch⟩, ⟨trivial, hβ0⟩⟩
      · refine ⟨Sum.inr (Sum.inr ⟨(α.length, β.length),
          (⟨α, hαm, hαc⟩, ⟨β, hβm, hβc⟩)⟩), ?_, Subtype.ext hPeq.symm⟩
        simp only [T, T₂, A_occ, C_le, Finset.inr_mem_disjSum, Finset.mem_sigma,
          Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨trivial, hocc⟩, ⟨trivial, hβle⟩⟩

private lemma card_motzkinConstrained_zero_zero (π : List SkewMotzkinStep) :
    (((finite_motzkinConstrainedPath π 0).toFinset).filter
      fun P ↦ P.1.patternHeight π = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨⟨0, SkewMotzkinPath.isMotzkin_zero, isPatternHeightConstrained_zero π⟩, ?_⟩
  ext P
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _⟩
    ext1
    exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
  · rintro rfl
    exact ⟨rfl, SkewMotzkinPath.patternHeight_zero π⟩

private lemma partialSeriesSum_motzkin_amplitude_eq (π : List SkewMotzkinStep) :
    (1 - X ^ 2 * motzkinArchOccSeries π) *
        partialSeriesSum (motzkinConstrainedFiberSeries ℤ π) (patternAmplitude π) =
      1 + X * motzkinConstrainedFiberSeries ℤ π 0 +
        X ^ 2 * motzkinArchAvoidSeries π * motzkinConstrainedFiberSeries ℤ π 0 := by
  have hfn : motzkinConstrainedFiberSeries ℤ π =
      statFiberSeries ℤ (fun P : MotzkinConstrainedPath π ↦ P.1.length)
        (finite_motzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) :=
    funext (motzkinConstrainedFiberSeries_def ℤ π)
  suffices h : partialSeriesSum (motzkinConstrainedFiberSeries ℤ π) (patternAmplitude π) =
      1 + X * motzkinConstrainedFiberSeries ℤ π 0 +
        X ^ 2 * motzkinArchAvoidSeries π * motzkinConstrainedFiberSeries ℤ π 0 +
        X ^ 2 * motzkinArchOccSeries π *
          partialSeriesSum (motzkinConstrainedFiberSeries ℤ π) (patternAmplitude π) by
    linear_combination h
  ext n
  rw [map_add, map_add, map_add, coeff_one, coeff_X_sq_mul_conv, coeff_X_sq_mul_conv]
  conv_lhs => rw [hfn, coeff_partialSeriesSum_statFiberSeries_eq_card_le]
  rcases n with _ | _ | m
  · simp only [↓reduceIte, coeff_zero_X_mul, add_zero]
    refine Nat.cast_eq_one.mpr ?_
    rw [Finset.card_eq_one]
    refine ⟨⟨0, SkewMotzkinPath.isMotzkin_zero, isPatternHeightConstrained_zero π⟩, ?_⟩
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _⟩
      ext1
      exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
    · rintro rfl
      exact ⟨rfl, by rw [SkewMotzkinPath.patternHeight_zero]; exact Nat.zero_le _⟩
  · have hlt : (1 : ℕ) < 2 := by omega
    simp only [Nat.one_ne_zero, hlt, ↓reduceIte, coeff_succ_X_mul,
      coeff_motzkinConstrainedFiberSeries, card_motzkinConstrained_zero_zero, Nat.cast_one,
      zero_add, add_zero]
    refine Nat.cast_eq_one.mpr ?_
    rw [Finset.card_eq_one]
    refine ⟨⟨SkewMotzkinPath.flatCons 0,
      (SkewMotzkinPath.isMotzkin_flatCons 0).mpr SkewMotzkinPath.isMotzkin_zero,
      (isPatternHeightConstrained_flatCons π 0).mpr
        ⟨SkewMotzkinPath.patternHeight_zero π, isPatternHeightConstrained_zero π⟩⟩, ?_⟩
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _⟩
      rcases (SkewMotzkinPath.isMotzkin_iff_firstReturn P.1).mp P.2.1 with
        h0 | ⟨γ, _, hPeq⟩ | ⟨α, β, _, _, hPeq⟩
      · rw [h0, SkewMotzkinPath.length_zero] at hlen; omega
      · rw [hPeq, SkewMotzkinPath.length_flatCons] at hlen
        have hγ0 : γ = 0 := (SkewMotzkinPath.length_eq_zero_iff γ).mp (by omega)
        exact Subtype.ext (by rw [hPeq, hγ0])
      · rw [hPeq, SkewMotzkinPath.length_archUD] at hlen; omega
    · rintro rfl
      exact ⟨rfl, by rw [SkewMotzkinPath.patternHeight_flatCons_zero]; exact Nat.zero_le _⟩
  · have hn2 : 2 ≤ m + 2 := by omega
    have hnotlt : ¬ m + 2 < 2 := by omega
    have hne0 : m + 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt,
      zero_add, coeff_succ_X_mul, card_motzkin_sublevel_amplitude π hn2]
    simp only [Nat.add_sub_cancel, coeff_motzkinConstrainedFiberSeries, Nat.cast_add,
      Nat.cast_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Nat.cast_mul, coeff_motzkinArchAvoidSeries]
    · refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Nat.cast_mul, coeff_motzkinArchOccSeries, hfn,
        coeff_partialSeriesSum_statFiberSeries_eq_card_le]

/-! ### Solving for `A_r` and extending to all `k` and arbitrary semirings `R` -/

private lemma cancel_one_sub_of_constantCoeff_eq_zero {g b₁ b₂ : ℤ⟦X⟧}
    (hg : constantCoeff g = 0) (heq : (1 - g) * b₁ = (1 - g) * b₂) : b₁ = b₂ := by
  have hu : IsUnit (1 - g) := isUnit_iff_constantCoeff.mpr (by simp [hg])
  exact hu.isRegular.left heq

private lemma partialSeriesSum_eq_add_amplitude {A : ℕ → ℤ⟦X⟧} {r : ℕ} (hr : 1 ≤ r)
    (hmid : ∀ i, 1 ≤ i → i < r → A i = 0) :
    partialSeriesSum A r = A 0 + A r := by
  have hsub := partialSeriesSum_sub_last A r
  have hsum0 : ∑ i ∈ Finset.range r, A i = A 0 := by
    refine Finset.sum_eq_single 0 (fun i hi hne ↦ ?_) (fun h0 ↦ ?_)
    · rw [Finset.mem_range] at hi
      exact hmid i (by omega) hi
    · exact absurd (Finset.mem_range.mpr hr) h0
  rw [hsum0] at hsub
  linear_combination hsub

private lemma dyckConstrainedFiberSeries_int_rc_of_ne_left {π : List SkewMotzkinStep}
    (hπ : ∀ s ∈ π, s ≠ .left) :
    dyckConstrainedFiberSeries ℤ (reverseComplementWord π) =
      dyckConstrainedFiberSeries ℤ π := by
  by_cases hr0 : patternAmplitude π = 0
  · rw [reverseComplementWord_eq_self_of_amplitude_zero hr0]
  · have hr : 1 ≤ patternAmplitude π := by omega
    let r := patternAmplitude π
    let σ := reverseComplementWord π
    have hrσ : patternAmplitude σ = r := patternAmplitude_reverseComplementWord hπ
    have h0 : dyckConstrainedFiberSeries ℤ σ 0 = dyckConstrainedFiberSeries ℤ π 0 :=
      dyckConstrainedFiberSeries_zero_rc_of_one_le hπ hr
    have hBr : partialSeriesSum (dyckConstrainedFiberSeries ℤ σ) r =
        partialSeriesSum (dyckConstrainedFiberSeries ℤ π) r := by
      have heqσ := partialSeriesSum_dyck_amplitude_eq σ
      rw [hrσ, dyckArchOccSeries_reverseComplementWord,
        dyckArchAvoidSeries_reverseComplementWord, h0] at heqσ
      have heqπ := partialSeriesSum_dyck_amplitude_eq π
      exact cancel_one_sub_of_constantCoeff_eq_zero (by simp) (heqσ.trans heqπ.symm)
    have hAr : dyckConstrainedFiberSeries ℤ σ r = dyckConstrainedFiberSeries ℤ π r := by
      have hsplitσ := partialSeriesSum_eq_add_amplitude (A := dyckConstrainedFiberSeries ℤ σ) hr
        fun i hi1 hir ↦ dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ hi1
          (by rw [hrσ]; exact hir)
      have hsplitπ := partialSeriesSum_eq_add_amplitude (A := dyckConstrainedFiberSeries ℤ π) hr
        fun i hi1 hir ↦ dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ hi1 hir
      rw [hsplitσ, hsplitπ, h0] at hBr
      exact add_left_cancel hBr
    have hrecσ : IsAnchoredMobiusRecurrence r X 0 (dyckConstrainedFiberSeries ℤ σ) := by
      rw [← hrσ]
      exact isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le ℤ (by omega)
    have hrecπ : IsAnchoredMobiusRecurrence r X 0 (dyckConstrainedFiberSeries ℤ π) :=
      isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le ℤ hr
    refine eq_of_isAnchoredMobiusRecurrence (by simp) hrecσ hrecπ fun i hi ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · exact h0
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hAr
      · rw [dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ (by omega)
          (by rw [hrσ]; exact hlt),
          dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ (by omega) hlt]

private lemma motzkinConstrainedFiberSeries_int_rc_of_ne_left {π : List SkewMotzkinStep}
    (hπ : ∀ s ∈ π, s ≠ .left) :
    motzkinConstrainedFiberSeries ℤ (reverseComplementWord π) =
      motzkinConstrainedFiberSeries ℤ π := by
  by_cases hr0 : patternAmplitude π = 0
  · rw [reverseComplementWord_eq_self_of_amplitude_zero hr0]
  · have hr : 1 ≤ patternAmplitude π := by omega
    let r := patternAmplitude π
    let σ := reverseComplementWord π
    have hrσ : patternAmplitude σ = r := patternAmplitude_reverseComplementWord hπ
    have h0 : motzkinConstrainedFiberSeries ℤ σ 0 = motzkinConstrainedFiberSeries ℤ π 0 :=
      motzkinConstrainedFiberSeries_zero_rc_of_one_le hπ hr
    have hBr : partialSeriesSum (motzkinConstrainedFiberSeries ℤ σ) r =
        partialSeriesSum (motzkinConstrainedFiberSeries ℤ π) r := by
      have heqσ := partialSeriesSum_motzkin_amplitude_eq σ
      rw [hrσ, motzkinArchOccSeries_reverseComplementWord,
        motzkinArchAvoidSeries_reverseComplementWord, h0] at heqσ
      have heqπ := partialSeriesSum_motzkin_amplitude_eq π
      exact cancel_one_sub_of_constantCoeff_eq_zero (by simp) (heqσ.trans heqπ.symm)
    have hAr : motzkinConstrainedFiberSeries ℤ σ r = motzkinConstrainedFiberSeries ℤ π r := by
      have hsplitσ := partialSeriesSum_eq_add_amplitude (A := motzkinConstrainedFiberSeries ℤ σ) hr
        fun i hi1 hir ↦ motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ hi1
          (by rw [hrσ]; exact hir)
      have hsplitπ := partialSeriesSum_eq_add_amplitude (A := motzkinConstrainedFiberSeries ℤ π) hr
        fun i hi1 hir ↦ motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ hi1 hir
      rw [hsplitσ, hsplitπ, h0] at hBr
      exact add_left_cancel hBr
    have hrecσ : IsAnchoredMobiusRecurrence r (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ σ) := by
      rw [← hrσ]
      exact isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries_of_one_le ℤ (by omega)
    have hrecπ : IsAnchoredMobiusRecurrence r (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ π) :=
      isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries_of_one_le ℤ hr
    refine eq_of_isAnchoredMobiusRecurrence (by simp) hrecσ hrecπ fun i hi ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · exact h0
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hAr
      · rw [motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ (by omega)
          (by rw [hrσ]; exact hlt),
          motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude ℤ (by omega) hlt]

/-! ### Main reversed-complement symmetry theorems -/

/-- Height-fiber generating-series symmetry for pattern-height constrained Motzkin paths: for every
pattern `π`, height `k : ℕ`, and coefficient semiring `R`,
`motzkinConstrainedFiberSeries R (reverseComplementWord π) k =
motzkinConstrainedFiberSeries R π k`. -/
theorem motzkinConstrainedFiberSeries_reverseComplementWord (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) (k : ℕ) :
    motzkinConstrainedFiberSeries R (reverseComplementWord π) k =
      motzkinConstrainedFiberSeries R π k := by
  by_cases hl : SkewMotzkinStep.left ∈ π
  · exact motzkinConstrainedFiberSeries_eq_of_mem_left R hl k
  · have hπ : ∀ s ∈ π, s ≠ .left := fun s hs heq ↦ hl (heq ▸ hs)
    have hint := congrFun (motzkinConstrainedFiberSeries_int_rc_of_ne_left hπ) k
    ext n
    have hn := congrArg (coeff n) hint
    rw [coeff_motzkinConstrainedFiberSeries, coeff_motzkinConstrainedFiberSeries,
      Nat.cast_inj] at hn
    rw [coeff_motzkinConstrainedFiberSeries, coeff_motzkinConstrainedFiberSeries, hn]

/-- Height-fiber generating-series symmetry for pattern-height constrained Dyck paths: for every
pattern `π`, height `k : ℕ`, and coefficient semiring `R`,
`dyckConstrainedFiberSeries R (reverseComplementWord π) k = dyckConstrainedFiberSeries R π k`. -/
theorem dyckConstrainedFiberSeries_reverseComplementWord (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) (k : ℕ) :
    dyckConstrainedFiberSeries R (reverseComplementWord π) k =
      dyckConstrainedFiberSeries R π k := by
  by_cases hl : SkewMotzkinStep.left ∈ π
  · exact dyckConstrainedFiberSeries_eq_of_mem_left R hl k
  · have hπ : ∀ s ∈ π, s ≠ .left := fun s hs heq ↦ hl (heq ▸ hs)
    have hint := congrFun (dyckConstrainedFiberSeries_int_rc_of_ne_left hπ) k
    ext n
    have hn := congrArg (coeff n) hint
    rw [coeff_dyckConstrainedFiberSeries, coeff_dyckConstrainedFiberSeries,
      Nat.cast_inj] at hn
    rw [coeff_dyckConstrainedFiberSeries, coeff_dyckConstrainedFiberSeries, hn]

/-- Partial-sum invariance for constrained Motzkin height fibers under `reverseComplementWord`. -/
@[simp, grind =]
theorem partialSeriesSum_motzkinConstrainedFiberSeries_reverseComplementWord (R : Type*)
    [Semiring R] (π : List SkewMotzkinStep) (k : ℕ) :
    partialSeriesSum (motzkinConstrainedFiberSeries R (reverseComplementWord π)) k =
      partialSeriesSum (motzkinConstrainedFiberSeries R π) k :=
  partialSeriesSum_congr fun i _ ↦ motzkinConstrainedFiberSeries_reverseComplementWord R π i

/-- Partial-sum invariance for constrained Dyck height fibers under `reverseComplementWord`. -/
@[simp, grind =]
theorem partialSeriesSum_dyckConstrainedFiberSeries_reverseComplementWord (R : Type*)
    [Semiring R] (π : List SkewMotzkinStep) (k : ℕ) :
    partialSeriesSum (dyckConstrainedFiberSeries R (reverseComplementWord π)) k =
      partialSeriesSum (dyckConstrainedFiberSeries R π) k :=
  partialSeriesSum_congr fun i _ ↦ dyckConstrainedFiberSeries_reverseComplementWord R π i

/-- Reversed-complement generating-series symmetry for pattern-height constrained Motzkin paths:
for every pattern `π` and coefficient semiring `R`,
`motzkinConstrainedSeries R (reverseComplementWord π) = motzkinConstrainedSeries R π`. -/
@[simp, grind =]
theorem motzkinConstrainedSeries_reverseComplementWord (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) :
    motzkinConstrainedSeries R (reverseComplementWord π) = motzkinConstrainedSeries R π := by
  ext n
  rcases exists_coeff_partialSeriesSum_motzkinConstrainedFiberSeries_eq R
    (reverseComplementWord π) n with ⟨K₁, hK₁⟩
  rcases exists_coeff_partialSeriesSum_motzkinConstrainedFiberSeries_eq R π n with ⟨K₂, hK₂⟩
  rw [← hK₁ (max K₁ K₂) (le_max_left _ _), ← hK₂ (max K₁ K₂) (le_max_right _ _),
    partialSeriesSum_motzkinConstrainedFiberSeries_reverseComplementWord]

/-- Reversed-complement generating-series symmetry for pattern-height constrained Dyck paths: for
every pattern `π` and coefficient semiring `R`,
`dyckConstrainedSeries R (reverseComplementWord π) = dyckConstrainedSeries R π`. -/
@[simp, grind =]
theorem dyckConstrainedSeries_reverseComplementWord (R : Type*) [Semiring R]
    (π : List SkewMotzkinStep) :
    dyckConstrainedSeries R (reverseComplementWord π) = dyckConstrainedSeries R π := by
  ext n
  rcases exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R
    (reverseComplementWord π) n with ⟨K₁, hK₁⟩
  rcases exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R π n with ⟨K₂, hK₂⟩
  rw [← hK₁ (max K₁ K₂) (le_max_left _ _), ← hK₂ (max K₁ K₂) (le_max_right _ _),
    partialSeriesSum_dyckConstrainedFiberSeries_reverseComplementWord]

/-! ### Explicit pattern-pair specializations (`DUU = DDU`, `UF = FD`, `UFDD = UUFD`) -/

/-- Pattern-pair specialization `DUU` and `DDU` ($\mathcal{C}(DDU) = DUU$) for constrained Motzkin
paths. -/
theorem motzkinConstrainedSeries_duu_eq_ddu (R : Type*) [Semiring R] :
    motzkinConstrainedSeries R [.down, .up, .up] =
      motzkinConstrainedSeries R [.down, .down, .up] := by
  have hrc : reverseComplementWord [.down, .down, .up] = [.down, .up, .up] := by decide
  rw [← hrc, motzkinConstrainedSeries_reverseComplementWord]

/-- Pattern-pair specialization `DUU` and `DDU` ($\mathcal{C}(DDU) = DUU$) for constrained Dyck
paths. -/
theorem dyckConstrainedSeries_duu_eq_ddu (R : Type*) [Semiring R] :
    dyckConstrainedSeries R [.down, .up, .up] =
      dyckConstrainedSeries R [.down, .down, .up] := by
  have hrc : reverseComplementWord [.down, .down, .up] = [.down, .up, .up] := by decide
  rw [← hrc, dyckConstrainedSeries_reverseComplementWord]

/-- Pattern-pair specialization `UF` and `FD` ($\mathcal{C}(FD) = UF$) for constrained Motzkin
paths. -/
theorem motzkinConstrainedSeries_uf_eq_fd (R : Type*) [Semiring R] :
    motzkinConstrainedSeries R [.up, .flat] =
      motzkinConstrainedSeries R [.flat, .down] := by
  have hrc : reverseComplementWord [.flat, .down] = [.up, .flat] := by decide
  rw [← hrc, motzkinConstrainedSeries_reverseComplementWord]

/-- Pattern-pair specialization `UFDD` and `UUFD` ($\mathcal{C}(UFDD) = UUFD$) for constrained
Motzkin paths. -/
theorem motzkinConstrainedSeries_ufdd_eq_uufd (R : Type*) [Semiring R] :
    motzkinConstrainedSeries R [.up, .flat, .down, .down] =
      motzkinConstrainedSeries R [.up, .up, .flat, .down] := by
  rw [← reverseComplementWord_ufdd, motzkinConstrainedSeries_reverseComplementWord]

/-- Pattern-pair specialization `UFDD` and `UUFD` ($\mathcal{C}(UFDD) = UUFD$) for constrained Dyck
paths. -/
theorem dyckConstrainedSeries_ufdd_eq_uufd (R : Type*) [Semiring R] :
    dyckConstrainedSeries R [.up, .flat, .down, .down] =
      dyckConstrainedSeries R [.up, .up, .flat, .down] := by
  rw [← reverseComplementWord_ufdd, dyckConstrainedSeries_reverseComplementWord]

/-! ### Proof-step counterexamples to $\phi(P) = \mathcal{C}(P)$ in Case (i) and Case (ii) -/

/-- Explicit Motzkin path $P = FUDF = \mathrm{flatCons}(\mathrm{archUD}(0, \mathrm{flatCons}(0)))$
witnessing that $\mathcal{C}(P)$ need not belong to $\mathcal{M}^{h_{\mathcal{C}(\pi)}, \ge}$ when
$P = F\alpha$ satisfies $h_\pi(F) = 0 = h_\pi(\alpha)$ and $h_\pi(P) = r_\pi$. -/
def caseIMotzkinCounterexamplePath : SkewMotzkinPath :=
  SkewMotzkinPath.flatCons (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.flatCons 0))

/-- Definitional unfolding of `caseIMotzkinCounterexamplePath`. -/
theorem caseIMotzkinCounterexamplePath_def :
    caseIMotzkinCounterexamplePath =
      SkewMotzkinPath.flatCons (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.flatCons 0)) := by
  rfl

/-- Step-word expansion of `caseIMotzkinCounterexamplePath`. -/
@[simp, grind =]
theorem toList_caseIMotzkinCounterexamplePath :
    caseIMotzkinCounterexamplePath.toList = [.flat, .up, .down, .flat] := by
  simp [caseIMotzkinCounterexamplePath_def]

/-- `caseIMotzkinCounterexamplePath` is a Motzkin path. -/
theorem isMotzkin_caseIMotzkinCounterexamplePath :
    caseIMotzkinCounterexamplePath.IsMotzkin := by
  simp [caseIMotzkinCounterexamplePath_def]

/-- Counterexample for $P = F\alpha$ with $\pi = FU$ (`[.flat, .up]`, $r_\pi = 1$,
$\mathcal{C}(\pi) = DF$): the Motzkin path `caseIMotzkinCounterexamplePath` ($FUDF$) belongs to
$\mathcal{M}^{h_{FU}, \ge}$ with $h_{FU}(FUDF) = 1$ and $h_{FU}(F) = 0 = h_{FU}(UDF)$, whereas its
reversed complement $\mathcal{C}(FUDF) = FUDF$ fails Condition ($R$) for $\mathcal{C}(FU) = DF$. -/
theorem case_i_reverseComplement_not_constrained :
    IsPatternHeightConstrained [.flat, .up] caseIMotzkinCounterexamplePath ∧
      caseIMotzkinCounterexamplePath.patternHeight [.flat, .up] = 1 ∧
      (SkewMotzkinPath.flatCons 0).patternHeight [.flat, .up] = 0 ∧
      (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.flatCons 0)).patternHeight [.flat, .up] = 0 ∧
      ¬ IsPatternHeightConstrained (reverseComplementWord [.flat, .up])
        (caseIMotzkinCounterexamplePath.reverseComplement
          isMotzkin_caseIMotzkinCounterexamplePath) := by
  have hrc : caseIMotzkinCounterexamplePath.reverseComplement
      isMotzkin_caseIMotzkinCounterexamplePath = caseIMotzkinCounterexamplePath := by
    ext1
    simp [caseIMotzkinCounterexamplePath_def]
  rw [hrc, caseIMotzkinCounterexamplePath_def]
  refine ⟨?_, by decide, SkewMotzkinPath.patternHeight_flatCons_zero _, by decide, ?_⟩
  · simp only [isPatternHeightConstrained_flatCons, isPatternHeightConstrained_archUD,
      isPatternHeightConstrained_zero, SkewMotzkinPath.patternHeight_flatCons_zero, and_true]
    decide
  · simp only [isPatternHeightConstrained_flatCons]
    intro h
    exact absurd h.1 (by decide)

/-- Explicit Motzkin path
$P = UDUDF = \mathrm{archUD}(0, \mathrm{archUD}(0, \mathrm{flatCons}(0)))$ witnessing that
$\mathcal{C}(P)$ need not belong to $\mathcal{M}^{h_{\mathcal{C}(\pi)}, \ge}$ when
$P = U\alpha D\beta$ satisfies $h_\pi(U\alpha D) = 0 = h_\pi(\beta)$ and $h_\pi(P) = r_\pi$. -/
def caseIIMotzkinCounterexamplePath : SkewMotzkinPath :=
  SkewMotzkinPath.archUD 0 (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.flatCons 0))

/-- Definitional unfolding of `caseIIMotzkinCounterexamplePath`. -/
theorem caseIIMotzkinCounterexamplePath_def :
    caseIIMotzkinCounterexamplePath =
      SkewMotzkinPath.archUD 0 (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.flatCons 0)) := by
  rfl

/-- Step-word expansion of `caseIIMotzkinCounterexamplePath`. -/
@[simp, grind =]
theorem toList_caseIIMotzkinCounterexamplePath :
    caseIIMotzkinCounterexamplePath.toList = [.up, .down, .up, .down, .flat] := by
  simp [caseIIMotzkinCounterexamplePath_def]

/-- `caseIIMotzkinCounterexamplePath` is a Motzkin path. -/
theorem isMotzkin_caseIIMotzkinCounterexamplePath :
    caseIIMotzkinCounterexamplePath.IsMotzkin := by
  simp [caseIIMotzkinCounterexamplePath_def]

/-- Motzkin counterexample for $P = U\alpha D\beta$ with $\pi = DU$ (`[.down, .up]`, $r_\pi = 1$,
$\mathcal{C}(\pi) = DU$): `caseIIMotzkinCounterexamplePath` ($UDUDF$) belongs to
$\mathcal{M}^{h_{DU}, \ge}$ with $h_{DU}(UDUDF) = 1$ and $h_{DU}(UD) = 0 = h_{DU}(UDF)$, whereas
its reversed complement $\mathcal{C}(UDUDF) = FUDUD$ fails Condition ($R$) for
$\mathcal{C}(DU) = DU$. -/
theorem case_ii_motzkin_reverseComplement_not_constrained :
    IsPatternHeightConstrained [.down, .up] caseIIMotzkinCounterexamplePath ∧
      caseIIMotzkinCounterexamplePath.patternHeight [.down, .up] = 1 ∧
      (SkewMotzkinPath.archUD 0 0).patternHeight [.down, .up] = 0 ∧
      (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.flatCons 0)).patternHeight [.down, .up] = 0 ∧
      ¬ IsPatternHeightConstrained (reverseComplementWord [.down, .up])
        (caseIIMotzkinCounterexamplePath.reverseComplement
          isMotzkin_caseIIMotzkinCounterexamplePath) := by
  have hrc : caseIIMotzkinCounterexamplePath.reverseComplement
      isMotzkin_caseIIMotzkinCounterexamplePath =
      SkewMotzkinPath.flatCons (SkewMotzkinPath.archUD 0 (SkewMotzkinPath.archUD 0 0)) := by
    ext1
    simp [caseIIMotzkinCounterexamplePath_def]
  rw [hrc, caseIIMotzkinCounterexamplePath_def]
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · simp only [isPatternHeightConstrained_archUD, isPatternHeightConstrained_flatCons,
      isPatternHeightConstrained_zero, SkewMotzkinPath.patternHeight_flatCons_zero, and_true]
    decide
  · simp only [isPatternHeightConstrained_flatCons]
    intro h
    exact absurd h.1 (by decide)

/-- Explicit Dyck path
$P = UDUUDDUD = \mathrm{archUD}(0, \mathrm{archUD}(\mathrm{archUD}(0, 0), \mathrm{archUD}(0, 0)))$
of semilength `4` witnessing that $\mathcal{C}(P)$ need not belong to
$\mathcal{D}^{h_{\mathcal{C}(\pi)}, \ge}$ when $P = U\alpha D\beta$ satisfies
$h_\pi(U\alpha D) = 0 = h_\pi(\beta)$ and $h_\pi(P) = r_\pi$. -/
def caseIIDyckCounterexamplePath : SkewMotzkinPath :=
  SkewMotzkinPath.archUD 0
    (SkewMotzkinPath.archUD (SkewMotzkinPath.archUD 0 0) (SkewMotzkinPath.archUD 0 0))

/-- Definitional unfolding of `caseIIDyckCounterexamplePath`. -/
theorem caseIIDyckCounterexamplePath_def :
    caseIIDyckCounterexamplePath =
      SkewMotzkinPath.archUD 0
        (SkewMotzkinPath.archUD (SkewMotzkinPath.archUD 0 0) (SkewMotzkinPath.archUD 0 0)) := by
  rfl

/-- Step-word expansion of `caseIIDyckCounterexamplePath`. -/
@[simp, grind =]
theorem toList_caseIIDyckCounterexamplePath :
    caseIIDyckCounterexamplePath.toList =
      [.up, .down, .up, .up, .down, .down, .up, .down] := by
  simp [caseIIDyckCounterexamplePath_def]

/-- `caseIIDyckCounterexamplePath` is a Dyck path. -/
theorem isDyck_caseIIDyckCounterexamplePath :
    caseIIDyckCounterexamplePath.IsDyck := by
  simp [caseIIDyckCounterexamplePath_def]

/-- Dyck counterexample for $P = U\alpha D\beta$ with $\pi = UDU$ (`[.up, .down, .up]`,
$r_\pi = 1$, $\mathcal{C}(\pi) = DUD$): `caseIIDyckCounterexamplePath` ($UDUUDDUD$) belongs to
$\mathcal{D}^{h_{UDU}, \ge}$ with $h_{UDU}(UDUUDDUD) = 1$ and $h_{UDU}(UD) = 0 = h_{UDU}(UUDDUD)$,
whereas its reversed complement $\mathcal{C}(UDUUDDUD) = UDUUDDUD$ fails Condition ($R$) for
$\mathcal{C}(UDU) = DUD$. -/
theorem case_ii_dyck_reverseComplement_not_constrained :
    IsPatternHeightConstrained [.up, .down, .up] caseIIDyckCounterexamplePath ∧
      caseIIDyckCounterexamplePath.patternHeight [.up, .down, .up] = 1 ∧
      (SkewMotzkinPath.archUD 0 0).patternHeight [.up, .down, .up] = 0 ∧
      SkewMotzkinPath.patternHeight [.up, .down, .up]
        (SkewMotzkinPath.archUD (SkewMotzkinPath.archUD 0 0) (SkewMotzkinPath.archUD 0 0)) = 0 ∧
      ¬ IsPatternHeightConstrained (reverseComplementWord [.up, .down, .up])
        (caseIIDyckCounterexamplePath.reverseComplement
          isDyck_caseIIDyckCounterexamplePath.isMotzkin) := by
  have hrc : caseIIDyckCounterexamplePath.reverseComplement
      isDyck_caseIIDyckCounterexamplePath.isMotzkin = caseIIDyckCounterexamplePath := by
    ext1
    simp [caseIIDyckCounterexamplePath_def]
  rw [hrc, caseIIDyckCounterexamplePath_def]
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · simp only [isPatternHeightConstrained_archUD, isPatternHeightConstrained_zero, and_true,
      true_and]
    decide
  · simp only [isPatternHeightConstrained_archUD]
    intro h
    exact absurd h.1 (by decide)

end Papers.arxiv_2110_02831
