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

public import PaperLib.Combinatorics.LatticePath.SkewMotzkin.Basic
public import PaperLib.Combinatorics.LatticePath.SkewMotzkin.FirstReturn
public import PaperLib.Combinatorics.LatticePath.SkewMotzkin.PatternHeight
public import Papers.arxiv_2110_02831.MobiusRecurrence

/-!
# Pattern-Height Constrained Lattice Path Classes and Generating Series

This module formalizes Condition ($R$), the four pattern-height constrained lattice path classes
(Dyck, Motzkin, skew Dyck, and skew Motzkin paths), their Section 1 specialization to path-height
constrained Dyck words $\mathcal{D}^{h,\ge}$, their Section 3 structural properties ($\pi$-avoidance
at height `0`, intermediate fiber vanishing for $1 \le k < r_\pi$, and ground-touching occurrences
at height $r_\pi$), and their ordinary and height-sliced generating series from Jean-Luc Baril and
Sergey Kirgizov, *Lattice paths with a first return decomposition constrained by the maximal height
of a pattern* (`arXiv:2110.02831v2`).

## Main declarations

- **Condition ($R$), path-height equivalence, and constrained path classes**:
  - `IsPatternHeightConstrained`, `IsPathHeightConstrained`, `isPathHeightConstrained_iff_up`:
    recursive first-return monotonicity condition ($R$) with respect to pattern height $h_\pi$ and
    path height $h = h_U$.
  - `DyckConstrainedPath`, `MotzkinConstrainedPath`, `SkewDyckConstrainedPath`,
    `SkewMotzkinConstrainedPath`: the four constrained path classes $\mathcal{A}^{h_\pi, \ge}$ with
    finite size fibers.
  - `dyckWordPathHeight`, `IsDyckWordPathHeightConstrained`, `dyckConstrainedUpEquiv`: explicit
    height-constrained `DyckWord` formulation and canonical semilength-preserving bijection with
    `DyckConstrainedPath [.up]`.
- **Structural characterizations of low-height fibers**:
  - `one_le_patternAmplitude_iff`, `one_le_patternAmplitude_of_forall_ne_flat`: positive amplitude
    criteria.
  - `isPatternHeightConstrained_of_not_infix`,
    `isPatternHeightConstrained_and_patternHeight_eq_zero_iff`,
    `isPatternHeightConstrained_and_patternHeight_eq_amplitude_iff`: characterizations of
    $\mathcal{A}_0$ and $\mathcal{A}_{r_\pi}$ when $r_\pi \ge 1$.
- **Generating series, height-fiber series, intermediate vanishing, and convergence**:
  - `dyckConstrainedSeries`, `dyckConstrainedFiberSeries`, `motzkinConstrainedSeries`,
    `motzkinConstrainedFiberSeries`, `skewDyckConstrainedSeries`, `skewDyckConstrainedFiberSeries`,
    `skewMotzkinConstrainedSeries`, `skewMotzkinConstrainedFiberSeries`: ordinary generating series
    $A(X)$ and statistic-fiber series $A_k(X)$, together with coefficient stabilization,
    product-topology convergence, and vanishing of $A_k(X)$ for $1 \le k < r_\pi$.

## Source correspondence

- `arXiv:2110.02831v2`:
  - Section 1, Eq. `` (height-constrained Dyck paths $\mathcal{D}^{h,\ge}$):
    `IsPathHeightConstrained`, `dyckWordPathHeight`, `IsDyckWordPathHeightConstrained`,
    `isDyckWordPathHeightConstrained_iff`, `dyckConstrainedUpEquiv`.
  - Section 3 (Condition ($R$) table, $h = h_U$, generating series $A(x), A_k(x), B_k(x)$, and
    characterizations of $\mathcal{A}_0$, $\mathcal{A}_k$ for $1 \le k < r_\pi$, and
    $\mathcal{A}_{r_\pi}$):
    `IsPatternHeightConstrained`, `isPathHeightConstrained_iff_up`, `DyckConstrainedPath`,
    `MotzkinConstrainedPath`, `SkewDyckConstrainedPath`, `SkewMotzkinConstrainedPath`,
    `isPatternHeightConstrained_of_not_infix`,
    `isPatternHeightConstrained_and_patternHeight_eq_zero_iff`,
    `isPatternHeightConstrained_and_patternHeight_eq_amplitude_iff`, `dyckConstrainedSeries`,
    `dyckConstrainedFiberSeries`, `motzkinConstrainedSeries`, `motzkinConstrainedFiberSeries`,
    `skewDyckConstrainedSeries`, `skewDyckConstrainedFiberSeries`, `skewMotzkinConstrainedSeries`,
    `skewMotzkinConstrainedFiberSeries`,
    `dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude`,
    `motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude`,
    `skewDyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude`,
    `skewMotzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02831

open Combinatorics Combinatorics.SkewMotzkinPath PowerSeries
open scoped PowerSeries

/-! ### Positive amplitude criteria and Condition ($R$) on `SkewMotzkinPath` -/

/-- A step pattern `π` has positive vertical amplitude `1 ≤ patternAmplitude π` if and only if `π`
contains at least one non-`flat` step. -/
theorem one_le_patternAmplitude_iff (π : List SkewMotzkinStep) :
    1 ≤ patternAmplitude π ↔ ∃ s ∈ π, s ≠ .flat := by
  have h0 := patternAmplitude_eq_zero_iff π
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hz : patternAmplitude π = 0 := h0.mpr hall
    omega
  · rintro ⟨s, hs, hne⟩
    by_contra hlt
    have hz : patternAmplitude π = 0 := by omega
    exact hne (h0.mp hz s hs)

/-- Every nonempty `flat`-free pattern `π` has positive amplitude `1 ≤ patternAmplitude π`. -/
theorem one_le_patternAmplitude_of_forall_ne_flat {π : List SkewMotzkinStep}
    (hπ : π ≠ []) (hflat : ∀ s ∈ π, s ≠ .flat) :
    1 ≤ patternAmplitude π := by
  cases π with
  | nil => exact absurd rfl hπ
  | cons s tail =>
    exact (one_le_patternAmplitude_iff _).mpr
      ⟨s, List.mem_cons_self, hflat s List.mem_cons_self⟩

/-- Single up-step pattern `[.up]` has vertical amplitude `1`. -/
@[simp, grind =]
theorem patternAmplitude_up : patternAmplitude [.up] = 1 := by decide

/-- Recursive first-return monotonicity condition ($R$) with respect to pattern height $h_\pi$:
- `0` (`[]`): `True`
- `flatCons γ` (`F γ`): `(flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ ...`
- `archUD α β` (`U α D β`): `(archUD α 0).patternHeight π ≥ β.patternHeight π ∧ ...`
- `archUL α hα` (`U α L`, `α ≠ 0`): `IsPatternHeightConstrained π α`
- `archULF α hα γ` (`U α L F γ`, `α ≠ 0`):
  `(flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ ...`. -/
def IsPatternHeightConstrained (π : List SkewMotzkinStep) (P : SkewMotzkinPath) : Prop :=
  match _hx : firstReturnEquiv P with
  | Sum.inl () => True
  | Sum.inr (Sum.inl γ) =>
    (flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ IsPatternHeightConstrained π γ
  | Sum.inr (Sum.inr (Sum.inl (α, β))) =>
    (archUD α 0).patternHeight π ≥ β.patternHeight π ∧
      IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π β
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) =>
    IsPatternHeightConstrained π α.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) =>
    (flatCons 0).patternHeight π ≥ γ.patternHeight π ∧
      IsPatternHeightConstrained π α.1 ∧ IsPatternHeightConstrained π γ
termination_by P.length
decreasing_by
  all_goals
    have hP : P = firstReturnEquiv.symm _ := firstReturnEquiv.eq_symm_apply.mpr _hx
    simp only [firstReturnEquiv_symm_flatCons, firstReturnEquiv_symm_archUD,
      firstReturnEquiv_symm_archUL, firstReturnEquiv_symm_archULF] at hP
    subst hP
    simp only [length_flatCons, length_archUD, length_archUL, length_archULF]
    omega

/-- Definitional five-way first-return unfolding of `IsPatternHeightConstrained`. -/
theorem isPatternHeightConstrained_def (π : List SkewMotzkinStep) (P : SkewMotzkinPath) :
    IsPatternHeightConstrained π P =
      match firstReturnEquiv P with
      | Sum.inl () => True
      | Sum.inr (Sum.inl γ) =>
        (flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ IsPatternHeightConstrained π γ
      | Sum.inr (Sum.inr (Sum.inl (α, β))) =>
        (archUD α 0).patternHeight π ≥ β.patternHeight π ∧
          IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π β
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) =>
        IsPatternHeightConstrained π α.1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) =>
        (flatCons 0).patternHeight π ≥ γ.patternHeight π ∧
          IsPatternHeightConstrained π α.1 ∧ IsPatternHeightConstrained π γ := by
  conv_lhs => rw [IsPatternHeightConstrained]
  cases firstReturnEquiv P with
  | inl u => rfl
  | inr s =>
    rcases s with γ | ⟨α, β⟩ | α | ⟨α, γ⟩ <;> rfl

@[simp]
theorem isPatternHeightConstrained_zero (π : List SkewMotzkinStep) :
    IsPatternHeightConstrained π (0 : SkewMotzkinPath) := by
  rw [isPatternHeightConstrained_def, firstReturnEquiv_zero]
  trivial

/-- Verbatim `flatCons` recurrence `(flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ ...`. -/
theorem isPatternHeightConstrained_flatCons_iff_ge (π : List SkewMotzkinStep)
    (γ : SkewMotzkinPath) :
    IsPatternHeightConstrained π (flatCons γ) ↔
      (flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ IsPatternHeightConstrained π γ := by
  rw [isPatternHeightConstrained_def, firstReturnEquiv_flatCons]

@[simp, grind =]
theorem isPatternHeightConstrained_flatCons (π : List SkewMotzkinStep) (γ : SkewMotzkinPath) :
    IsPatternHeightConstrained π (flatCons γ) ↔
      γ.patternHeight π = 0 ∧ IsPatternHeightConstrained π γ := by
  rw [isPatternHeightConstrained_flatCons_iff_ge, SkewMotzkinPath.patternHeight_flatCons_zero,
    ge_iff_le, Nat.le_zero]

@[simp, grind =]
theorem isPatternHeightConstrained_archUD (π : List SkewMotzkinStep) (α β : SkewMotzkinPath) :
    IsPatternHeightConstrained π (archUD α β) ↔
      β.patternHeight π ≤ (archUD α 0).patternHeight π ∧
        IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π β := by
  rw [isPatternHeightConstrained_def, firstReturnEquiv_archUD]

@[simp, grind =]
theorem isPatternHeightConstrained_archUL (π : List SkewMotzkinStep) (α : SkewMotzkinPath)
    (hα : α ≠ 0) :
    IsPatternHeightConstrained π (archUL α hα) ↔ IsPatternHeightConstrained π α := by
  rw [isPatternHeightConstrained_def, firstReturnEquiv_archUL]

/-- Verbatim `archULF` recurrence `(flatCons 0).patternHeight π ≥ γ.patternHeight π ∧ ...`. -/
theorem isPatternHeightConstrained_archULF_iff_ge (π : List SkewMotzkinStep) (α : SkewMotzkinPath)
    (hα : α ≠ 0) (γ : SkewMotzkinPath) :
    IsPatternHeightConstrained π (archULF α hα γ) ↔
      (flatCons 0).patternHeight π ≥ γ.patternHeight π ∧
        IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π γ := by
  rw [isPatternHeightConstrained_def, firstReturnEquiv_archULF]

@[simp, grind =]
theorem isPatternHeightConstrained_archULF (π : List SkewMotzkinStep) (α : SkewMotzkinPath)
    (hα : α ≠ 0) (γ : SkewMotzkinPath) :
    IsPatternHeightConstrained π (archULF α hα γ) ↔
      γ.patternHeight π = 0 ∧ IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π γ := by
  rw [isPatternHeightConstrained_archULF_iff_ge, SkewMotzkinPath.patternHeight_flatCons_zero,
    ge_iff_le, Nat.le_zero]

/-- Decidability of `IsPatternHeightConstrained π P`. -/
instance instDecidableIsPatternHeightConstrained (π : List SkewMotzkinStep)
    (P : SkewMotzkinPath) : Decidable (IsPatternHeightConstrained π P) :=
  firstReturnInduction
    (motive := fun Q ↦ Decidable (IsPatternHeightConstrained π Q))
    (isTrue (isPatternHeightConstrained_zero π))
    (fun γ dγ ↦
      let _ : Decidable (IsPatternHeightConstrained π γ) := dγ
      decidable_of_iff (γ.patternHeight π = 0 ∧ IsPatternHeightConstrained π γ)
        (isPatternHeightConstrained_flatCons π γ).symm)
    (fun α β dα dβ ↦
      let _ : Decidable (IsPatternHeightConstrained π α) := dα
      let _ : Decidable (IsPatternHeightConstrained π β) := dβ
      decidable_of_iff
        (β.patternHeight π ≤ (archUD α 0).patternHeight π ∧
          IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π β)
        (isPatternHeightConstrained_archUD π α β).symm)
    (fun α hα dα ↦
      let _ : Decidable (IsPatternHeightConstrained π α) := dα
      decidable_of_iff (IsPatternHeightConstrained π α)
        (isPatternHeightConstrained_archUL π α hα).symm)
    (fun α hα γ dα dγ ↦
      let _ : Decidable (IsPatternHeightConstrained π α) := dα
      let _ : Decidable (IsPatternHeightConstrained π γ) := dγ
      decidable_of_iff
        (γ.patternHeight π = 0 ∧ IsPatternHeightConstrained π α ∧ IsPatternHeightConstrained π γ)
        (isPatternHeightConstrained_archULF π α hα γ).symm)
    P

/-- Path-height first-return monotonicity condition ($R$) defined directly in terms of `pathHeight`
($h$). -/
def IsPathHeightConstrained (P : SkewMotzkinPath) : Prop :=
  match _hx : firstReturnEquiv P with
  | Sum.inl () => True
  | Sum.inr (Sum.inl γ) =>
    (flatCons 0).pathHeight ≥ γ.pathHeight ∧ IsPathHeightConstrained γ
  | Sum.inr (Sum.inr (Sum.inl (α, β))) =>
    (archUD α 0).pathHeight ≥ β.pathHeight ∧
      IsPathHeightConstrained α ∧ IsPathHeightConstrained β
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) =>
    IsPathHeightConstrained α.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) =>
    (flatCons 0).pathHeight ≥ γ.pathHeight ∧
      IsPathHeightConstrained α.1 ∧ IsPathHeightConstrained γ
termination_by P.length
decreasing_by
  all_goals
    have hP : P = firstReturnEquiv.symm _ := firstReturnEquiv.eq_symm_apply.mpr _hx
    simp only [firstReturnEquiv_symm_flatCons, firstReturnEquiv_symm_archUD,
      firstReturnEquiv_symm_archUL, firstReturnEquiv_symm_archULF] at hP
    subst hP
    simp only [length_flatCons, length_archUD, length_archUL, length_archULF]
    omega

/-- Definitional five-way first-return unfolding of `IsPathHeightConstrained`. -/
theorem isPathHeightConstrained_def (P : SkewMotzkinPath) :
    IsPathHeightConstrained P =
      match firstReturnEquiv P with
      | Sum.inl () => True
      | Sum.inr (Sum.inl γ) =>
        (flatCons 0).pathHeight ≥ γ.pathHeight ∧ IsPathHeightConstrained γ
      | Sum.inr (Sum.inr (Sum.inl (α, β))) =>
        (archUD α 0).pathHeight ≥ β.pathHeight ∧
          IsPathHeightConstrained α ∧ IsPathHeightConstrained β
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) =>
        IsPathHeightConstrained α.1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) =>
        (flatCons 0).pathHeight ≥ γ.pathHeight ∧
          IsPathHeightConstrained α.1 ∧ IsPathHeightConstrained γ := by
  conv_lhs => rw [IsPathHeightConstrained]
  cases firstReturnEquiv P with
  | inl u => rfl
  | inr s =>
    rcases s with γ | ⟨α, β⟩ | α | ⟨α, γ⟩ <;> rfl

@[simp, grind =]
theorem pathHeight_zero : (0 : SkewMotzkinPath).pathHeight = 0 := by
  rw [SkewMotzkinPath.pathHeight_eq_patternHeight_up, SkewMotzkinPath.patternHeight_zero]

@[simp, grind =]
theorem pathHeight_flatCons_zero : (flatCons 0).pathHeight = 0 := by
  rw [SkewMotzkinPath.pathHeight_eq_patternHeight_up, SkewMotzkinPath.patternHeight_flatCons_zero]

@[simp]
theorem isPathHeightConstrained_zero : IsPathHeightConstrained (0 : SkewMotzkinPath) := by
  rw [isPathHeightConstrained_def, firstReturnEquiv_zero]
  trivial

@[simp, grind =]
theorem isPathHeightConstrained_flatCons (γ : SkewMotzkinPath) :
    IsPathHeightConstrained (flatCons γ) ↔ γ.pathHeight = 0 ∧ IsPathHeightConstrained γ := by
  rw [isPathHeightConstrained_def, firstReturnEquiv_flatCons]
  dsimp only
  rw [pathHeight_flatCons_zero, ge_iff_le, Nat.le_zero]

@[simp, grind =]
theorem isPathHeightConstrained_archUD (α β : SkewMotzkinPath) :
    IsPathHeightConstrained (archUD α β) ↔
      β.pathHeight ≤ (archUD α 0).pathHeight ∧
        IsPathHeightConstrained α ∧ IsPathHeightConstrained β := by
  rw [isPathHeightConstrained_def, firstReturnEquiv_archUD]

@[simp, grind =]
theorem isPathHeightConstrained_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    IsPathHeightConstrained (archUL α hα) ↔ IsPathHeightConstrained α := by
  rw [isPathHeightConstrained_def, firstReturnEquiv_archUL]

@[simp, grind =]
theorem isPathHeightConstrained_archULF (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) :
    IsPathHeightConstrained (archULF α hα γ) ↔
      γ.pathHeight = 0 ∧ IsPathHeightConstrained α ∧ IsPathHeightConstrained γ := by
  rw [isPathHeightConstrained_def, firstReturnEquiv_archULF]
  dsimp only
  rw [pathHeight_flatCons_zero, ge_iff_le, Nat.le_zero]

/-- Because path height $h$ equals pattern height $h_U$ on all skew Motzkin paths,
`IsPathHeightConstrained` is equivalent to `IsPatternHeightConstrained [.up]`. -/
theorem isPathHeightConstrained_iff_up (P : SkewMotzkinPath) :
    IsPathHeightConstrained P ↔ IsPatternHeightConstrained [.up] P := by
  refine firstReturnInduction
    (motive := fun Q ↦ IsPathHeightConstrained Q ↔ IsPatternHeightConstrained [.up] Q)
    ?_ ?_ ?_ ?_ ?_ P
  · simp
  · intro γ ih
    simp [SkewMotzkinPath.pathHeight_eq_patternHeight_up, ih]
  · intro α β ihα ihβ
    simp [SkewMotzkinPath.pathHeight_eq_patternHeight_up, ihα, ihβ]
  · intro α hα ihα
    simp [ihα]
  · intro α hα γ ihα ihγ
    simp [SkewMotzkinPath.pathHeight_eq_patternHeight_up, ihα, ihγ]

/-- Decidability of `IsPathHeightConstrained P`. -/
instance instDecidableIsPathHeightConstrained (P : SkewMotzkinPath) :
    Decidable (IsPathHeightConstrained P) :=
  decidable_of_iff (IsPatternHeightConstrained [.up] P) (isPathHeightConstrained_iff_up P).symm

/-! ### Structural properties: $\pi$-avoidance, $\mathcal{A}_0$, and $\mathcal{A}_{r_\pi}$ -/

private lemma infix_of_sublist_arch {u v : List SkewMotzkinStep} (h : u <:+: v)
    {w : List SkewMotzkinStep} (hvw : v <:+: w) : u <:+: w :=
  h.trans hvw

/-- Every path `P` avoiding `π` as a contiguous factor satisfies
`IsPatternHeightConstrained π P`. -/
theorem isPatternHeightConstrained_of_not_infix {P : SkewMotzkinPath}
    {π : List SkewMotzkinStep} (h : ¬ π <:+: P.toList) :
    IsPatternHeightConstrained π P := by
  refine firstReturnInduction
    (motive := fun Q ↦ ¬ π <:+: Q.toList → IsPatternHeightConstrained π Q)
    ?_ ?_ ?_ ?_ ?_ P h
  · intro _
    exact isPatternHeightConstrained_zero π
  · intro γ ih hno
    have hγ : ¬ π <:+: γ.toList := fun hinf ↦
      hno (infix_of_sublist_arch hinf ⟨[.flat], [], by simp⟩)
    rw [isPatternHeightConstrained_flatCons]
    exact ⟨SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hγ, ih hγ⟩
  · intro α β ihα ihβ hno
    have hα : ¬ π <:+: α.toList := fun hinf ↦
      hno (infix_of_sublist_arch hinf ⟨[.up], .down :: β.toList, by simp⟩)
    have hβ : ¬ π <:+: β.toList := fun hinf ↦
      hno (infix_of_sublist_arch hinf ⟨.up :: (α.toList ++ [.down]), [], by simp⟩)
    rw [isPatternHeightConstrained_archUD, SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hβ]
    exact ⟨Nat.zero_le _, ihα hα, ihβ hβ⟩
  · intro α hα ihα hno
    have hα' : ¬ π <:+: α.toList := fun hinf ↦
      hno (infix_of_sublist_arch hinf ⟨[.up], [.left], by simp⟩)
    rw [isPatternHeightConstrained_archUL]
    exact ihα hα'
  · intro α hα γ ihα ihγ hno
    have hα' : ¬ π <:+: α.toList := fun hinf ↦
      hno (infix_of_sublist_arch hinf ⟨[.up], .left :: .flat :: γ.toList, by simp⟩)
    have hγ : ¬ π <:+: γ.toList := fun hinf ↦
      hno (infix_of_sublist_arch hinf ⟨.up :: (α.toList ++ [.left, .flat]), [], by simp⟩)
    rw [isPatternHeightConstrained_archULF]
    exact ⟨SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hγ, ihα hα', ihγ hγ⟩

/-- Characterization of $\mathcal{A}_0$ when `1 ≤ patternAmplitude π`: a skew Motzkin path `P` is
`π`-height constrained with `P.patternHeight π = 0` if and only if `P` avoids `π`. -/
theorem isPatternHeightConstrained_and_patternHeight_eq_zero_iff {P : SkewMotzkinPath}
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    IsPatternHeightConstrained π P ∧ P.patternHeight π = 0 ↔ ¬ π <:+: P.toList :=
  ⟨fun ⟨_, h0⟩ ↦ (SkewMotzkinPath.patternHeight_eq_zero_iff_not_infix hr).mp h0,
    fun hno ↦ ⟨isPatternHeightConstrained_of_not_infix hno,
      SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hno⟩⟩

/-- When `1 ≤ patternAmplitude π`, `P.patternHeight π = patternAmplitude π` holds if and only if
`π` occurs in `P` and every occurrence of `π` in `P` touches the $x$-axis
(`P.occMinHeight π i = 0`). -/
theorem patternHeight_eq_patternAmplitude_iff {P : SkewMotzkinPath}
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    P.patternHeight π = patternAmplitude π ↔
      π <:+: P.toList ∧ ∀ i ∈ occIndices π P.toList, P.occMinHeight π i = 0 := by
  constructor
  · intro heq
    have hinf : π <:+: P.toList := SkewMotzkinPath.infix_of_one_le_patternHeight (by omega)
    refine ⟨hinf, fun i hi ↦ ?_⟩
    have hle := SkewMotzkinPath.occHeight_le_patternHeight hi
    have hsum := SkewMotzkinPath.occHeight_eq_occMinHeight_add_patternAmplitude hi
    omega
  · rintro ⟨hinf, hall⟩
    refine le_antisymm ?_ (SkewMotzkinPath.patternAmplitude_le_patternHeight hinf)
    rw [SkewMotzkinPath.patternHeight_def]
    refine Finset.sup_le fun i hi ↦ ?_
    rw [SkewMotzkinPath.occHeight_eq_occMinHeight_add_patternAmplitude hi, hall i hi, zero_add]

/-- Characterization of $\mathcal{A}_{r_\pi}$ when `1 ≤ patternAmplitude π`: a constrained path
`P` satisfies `P.patternHeight π = patternAmplitude π` if and only if `π` occurs in `P` and every
occurrence of `π` in `P` touches the $x$-axis (`P.occMinHeight π i = 0`). -/
theorem isPatternHeightConstrained_and_patternHeight_eq_amplitude_iff
    {P : SkewMotzkinPath} {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    IsPatternHeightConstrained π P ∧ P.patternHeight π = patternAmplitude π ↔
      IsPatternHeightConstrained π P ∧ π <:+: P.toList ∧
        ∀ i ∈ occIndices π P.toList, P.occMinHeight π i = 0 :=
  and_congr_right fun _ ↦ patternHeight_eq_patternAmplitude_iff hr

/-! ### Constrained path classes and size-fiber finiteness -/

/-- The class $\mathcal{D}^{h_\pi, \ge}$ of Dyck paths satisfying Condition ($R$) for pattern `π`
(graded by semilength). -/
abbrev DyckConstrainedPath (π : List SkewMotzkinStep) : Type :=
  {P : SkewMotzkinPath // P.IsDyck ∧ IsPatternHeightConstrained π P}

/-- The class $\mathcal{M}^{h_\pi, \ge}$ of Motzkin paths satisfying Condition ($R$) for pattern
`π` (graded by length). -/
abbrev MotzkinConstrainedPath (π : List SkewMotzkinStep) : Type :=
  {P : SkewMotzkinPath // P.IsMotzkin ∧ IsPatternHeightConstrained π P}

/-- The class $\mathcal{SD}^{h_\pi, \ge}$ of skew Dyck paths satisfying Condition ($R$) for pattern
`π` (graded by semilength). -/
abbrev SkewDyckConstrainedPath (π : List SkewMotzkinStep) : Type :=
  {P : SkewMotzkinPath // P.IsSkewDyck ∧ IsPatternHeightConstrained π P}

/-- The class $\mathcal{SM}^{h_\pi, \ge}$ of skew Motzkin paths satisfying Condition ($R$) for
pattern `π` (graded by length). -/
abbrev SkewMotzkinConstrainedPath (π : List SkewMotzkinStep) : Type :=
  {P : SkewMotzkinPath // IsPatternHeightConstrained π P}

/-- Every fixed-semilength fiber of `DyckConstrainedPath π` is finite. -/
theorem finite_dyckConstrainedPath (π : List SkewMotzkinStep) (n : ℕ) :
    {P : DyckConstrainedPath π | P.1.semilength = n}.Finite := by
  refine ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).preimage
    Subtype.val_injective.injOn).subset fun P hP ↦ ?_
  exact ⟨P.2.1.isSkewDyck, hP⟩

/-- Every fixed-length fiber of `MotzkinConstrainedPath π` is finite. -/
theorem finite_motzkinConstrainedPath (π : List SkewMotzkinStep) (n : ℕ) :
    {P : MotzkinConstrainedPath π | P.1.length = n}.Finite :=
  (SkewMotzkinPath.finite_length_eq n).preimage Subtype.val_injective.injOn

/-- Every fixed-semilength fiber of `SkewDyckConstrainedPath π` is finite. -/
theorem finite_skewDyckConstrainedPath (π : List SkewMotzkinStep) (n : ℕ) :
    {P : SkewDyckConstrainedPath π | P.1.semilength = n}.Finite := by
  refine ((SkewMotzkinPath.finite_isSkewDyck_and_semilength_eq n).preimage
    Subtype.val_injective.injOn).subset fun P hP ↦ ?_
  exact ⟨P.2.1, hP⟩

/-- Every fixed-length fiber of `SkewMotzkinConstrainedPath π` is finite. -/
theorem finite_skewMotzkinConstrainedPath (π : List SkewMotzkinStep) (n : ℕ) :
    {P : SkewMotzkinConstrainedPath π | P.1.length = n}.Finite :=
  (SkewMotzkinPath.finite_length_eq n).preimage Subtype.val_injective.injOn

/-! ### Explicit `DyckWord` formulation of $\mathcal{D}^{h,\ge}$ and equivalence -/

/-- Maximal ordinate $h(w) = \max_{0 \le i \le |w|} (\mathrm{count}_U(w_{< i}) -
\mathrm{count}_D(w_{< i}))$ reached along a `DyckWord`. -/
def dyckWordPathHeight (w : DyckWord) : ℕ :=
  (Finset.range (w.toList.length + 1)).sup fun i ↦
    (w.toList.take i).count .U - (w.toList.take i).count .D

/-- Definitional unfolding of `dyckWordPathHeight`. -/
theorem dyckWordPathHeight_def (w : DyckWord) :
    dyckWordPathHeight w = (Finset.range (w.toList.length + 1)).sup fun i ↦
      (w.toList.take i).count .U - (w.toList.take i).count .D := rfl

@[simp, grind =]
theorem dyckWordPathHeight_zero : dyckWordPathHeight (0 : DyckWord) = 0 := by
  decide

/-- First-return height monotonicity predicate $\mathcal{D}^{h,\ge}$ directly on `DyckWord`:
`0` belongs to $\mathcal{D}^{h,\ge}$, and a nonempty `DyckWord` `w` belongs to $\mathcal{D}^{h,\ge}$
iff `w.insidePart` and `w.outsidePart` belong to $\mathcal{D}^{h,\ge}$ and
`dyckWordPathHeight w.insidePart.nest ≥ dyckWordPathHeight w.outsidePart`. -/
def IsDyckWordPathHeightConstrained (w : DyckWord) : Prop :=
  if w = 0 then True
  else
    IsDyckWordPathHeightConstrained w.insidePart ∧
      IsDyckWordPathHeightConstrained w.outsidePart ∧
      dyckWordPathHeight w.insidePart.nest ≥ dyckWordPathHeight w.outsidePart
termination_by w.semilength
decreasing_by
  · exact w.semilength_insidePart_lt ‹_›
  · exact w.semilength_outsidePart_lt ‹_›

/-- Characterization of `IsDyckWordPathHeightConstrained` matching the Section 1 first-return
definition: `w = 0` or `w.insidePart` and `w.outsidePart` satisfy
`IsDyckWordPathHeightConstrained` with `h(nest insidePart) ≥ h(outsidePart)`. -/
theorem isDyckWordPathHeightConstrained_iff (w : DyckWord) :
    IsDyckWordPathHeightConstrained w ↔
      w = 0 ∨
        (IsDyckWordPathHeightConstrained w.insidePart ∧
          IsDyckWordPathHeightConstrained w.outsidePart ∧
          dyckWordPathHeight w.insidePart.nest ≥ dyckWordPathHeight w.outsidePart) := by
  conv_lhs => rw [IsDyckWordPathHeightConstrained]
  by_cases hw : w = 0 <;> simp [hw]

@[simp]
theorem isDyckWordPathHeightConstrained_zero :
    IsDyckWordPathHeightConstrained (0 : DyckWord) := by
  rw [isDyckWordPathHeightConstrained_iff]
  exact Or.inl rfl

/-- Decidability of `IsDyckWordPathHeightConstrained`. -/
instance instDecidableIsDyckWordPathHeightConstrained (w : DyckWord) :
    Decidable (IsDyckWordPathHeightConstrained w) :=
  if hw : w = 0 then isTrue (hw ▸ isDyckWordPathHeightConstrained_zero)
  else
    let _ : Decidable (IsDyckWordPathHeightConstrained w.insidePart) :=
      instDecidableIsDyckWordPathHeightConstrained w.insidePart
    let _ : Decidable (IsDyckWordPathHeightConstrained w.outsidePart) :=
      instDecidableIsDyckWordPathHeightConstrained w.outsidePart
    decidable_of_iff
      (IsDyckWordPathHeightConstrained w.insidePart ∧
        IsDyckWordPathHeightConstrained w.outsidePart ∧
        dyckWordPathHeight w.insidePart.nest ≥ dyckWordPathHeight w.outsidePart)
      (by
        rw [isDyckWordPathHeightConstrained_iff (w := w)]
        exact ⟨Or.inr, fun h ↦ h.resolve_left hw⟩)
termination_by w.semilength
decreasing_by
  · exact w.semilength_insidePart_lt hw
  · exact w.semilength_outsidePart_lt hw

private lemma dyckStep_scanPoints_snd :
    ∀ (u : List DyckStep) (p₀ : ℤ × ℤ) (i : ℕ) (hi : i ≤ u.length),
      ((SkewMotzkinStep.scanPoints p₀ (u.map DyckStep.toSkewMotzkinStep))[i]'(by simp; omega)).2 =
        p₀.2 + ((u.take i).count .U : ℤ) - ((u.take i).count .D : ℤ)
  | _, _, 0, _ => by simp [SkewMotzkinStep.getElem_scanPoints_zero]
  | [], _, _ + 1, hi => by simp at hi
  | s :: u, p₀, i + 1, hi => by
    have ih := dyckStep_scanPoints_snd u
      (p₀.1 + s.toSkewMotzkinStep.dx, p₀.2 + s.toSkewMotzkinStep.dy) i
      (Nat.le_of_succ_le_succ hi)
    simp only [List.map_cons, SkewMotzkinStep.scanPoints_cons, List.getElem_cons_succ]
    rw [ih]
    cases s <;> simp [List.take_succ_cons] <;> omega

/-- `SkewMotzkinPath.dyckEquiv.symm` preserves path height ($h$). -/
@[simp, grind =]
theorem pathHeight_dyckEquiv_symm (w : DyckWord) :
    (SkewMotzkinPath.dyckEquiv.symm w).1.pathHeight = dyckWordPathHeight w := by
  have hc := (SkewMotzkinPath.dyckEquiv.symm w).1.coe_pathHeight
  rw [SkewMotzkinPath.toList_dyckEquiv_symm] at hc
  refine Nat.cast_inj (R := ℤ).mp (hc.trans (le_antisymm ?_ ?_))
  · refine SkewMotzkinStep.maxOrdinate_le_iff (p₀ := (0, 0)).mpr fun pt hpt ↦ ?_
    rcases List.mem_iff_getElem.mp hpt with ⟨i, hi, rfl⟩
    simp only [SkewMotzkinStep.length_scanPoints, List.length_map] at hi
    rw [dyckStep_scanPoints_snd w.toList (0, 0) i (by omega)]
    have hle_cnt := w.count_D_le_count_U i
    have hle_sup : (w.toList.take i).count .U - (w.toList.take i).count .D ≤
        dyckWordPathHeight w := by
      rw [dyckWordPathHeight_def]
      exact Finset.le_sup (f := fun j ↦ (w.toList.take j).count .U - (w.toList.take j).count .D)
        (Finset.mem_range.mpr hi)
    omega
  · rw [dyckWordPathHeight_def]
    have hsup : ∀ i ∈ Finset.range (w.toList.length + 1),
        (((w.toList.take i).count .U - (w.toList.take i).count .D : ℕ) : ℤ) ≤
          SkewMotzkinStep.maxOrdinate 0 (w.toList.map DyckStep.toSkewMotzkinStep) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hmem : (SkewMotzkinStep.scanPoints (0, 0)
          (w.toList.map DyckStep.toSkewMotzkinStep))[i]'(by simp; omega) ∈
          SkewMotzkinStep.scanPoints (0, 0) (w.toList.map DyckStep.toSkewMotzkinStep) :=
        List.getElem_mem _
      have hle := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hmem
      rw [dyckStep_scanPoints_snd w.toList (0, 0) i (by omega)] at hle
      dsimp only at hle
      have hle_cnt := w.count_D_le_count_U i
      omega
    rcases Finset.exists_mem_eq_sup (Finset.range (w.toList.length + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun j ↦ (w.toList.take j).count .U - (w.toList.take j).count .D) with ⟨i, hi, heq⟩
    rw [heq]
    exact hsup i hi

/-- `SkewMotzkinPath.dyckEquiv` preserves path height ($h$). -/
@[simp, grind =]
theorem dyckWordPathHeight_dyckEquiv (P : {P : SkewMotzkinPath // P.IsDyck}) :
    dyckWordPathHeight (SkewMotzkinPath.dyckEquiv P) = P.1.pathHeight := by
  rw [← pathHeight_dyckEquiv_symm (SkewMotzkinPath.dyckEquiv P),
    SkewMotzkinPath.dyckEquiv.symm_apply_apply]

private lemma dyckEquiv_symm_zero_val :
    (SkewMotzkinPath.dyckEquiv.symm 0).1 = 0 := by
  ext1
  rw [SkewMotzkinPath.toList_dyckEquiv_symm]
  rfl

private lemma dyckEquiv_symm_nest_add_val (w₁ w₂ : DyckWord) :
    (SkewMotzkinPath.dyckEquiv.symm (w₁.nest + w₂)).1 =
      SkewMotzkinPath.archUD (SkewMotzkinPath.dyckEquiv.symm w₁).1
        (SkewMotzkinPath.dyckEquiv.symm w₂).1 := by
  ext1
  rw [SkewMotzkinPath.toList_dyckEquiv_symm, SkewMotzkinPath.toList_archUD,
    SkewMotzkinPath.toList_dyckEquiv_symm, SkewMotzkinPath.toList_dyckEquiv_symm]
  change (([DyckStep.U] ++ w₁.toList ++ [DyckStep.D]) ++ w₂.toList).map
    DyckStep.toSkewMotzkinStep = _
  simp

private lemma dyckEquiv_symm_nest_val (w₁ : DyckWord) :
    (SkewMotzkinPath.dyckEquiv.symm w₁.nest).1 =
      SkewMotzkinPath.archUD (SkewMotzkinPath.dyckEquiv.symm w₁).1 0 := by
  simpa [dyckEquiv_symm_zero_val] using dyckEquiv_symm_nest_add_val w₁ 0

private lemma isPatternHeightConstrained_up_dyckEquiv_symm_aux :
    ∀ (m : ℕ) (w : DyckWord), w.semilength ≤ m →
      (IsPatternHeightConstrained [.up] (SkewMotzkinPath.dyckEquiv.symm w).1 ↔
        IsDyckWordPathHeightConstrained w)
  | 0, w, hm => by
    have hw0 : w = 0 := by
      have hlen : w.toList.length = 0 := by
        rw [← w.two_mul_semilength_eq_length]
        omega
      exact DyckWord.toList_eq_nil.mp (List.length_eq_zero_iff.mp hlen)
    subst hw0
    simp [dyckEquiv_symm_zero_val]
  | m + 1, w, hm => by
    by_cases hw : w = 0
    · subst hw
      simp [dyckEquiv_symm_zero_val]
    · have hdecomp : w.insidePart.nest + w.outsidePart = w := w.nest_insidePart_add_outsidePart hw
      have hval : (SkewMotzkinPath.dyckEquiv.symm w).1 =
          SkewMotzkinPath.archUD (SkewMotzkinPath.dyckEquiv.symm w.insidePart).1
            (SkewMotzkinPath.dyckEquiv.symm w.outsidePart).1 := by
        conv_lhs => rw [← hdecomp, dyckEquiv_symm_nest_add_val]
      have hin_lt := w.semilength_insidePart_lt hw
      have hout_lt := w.semilength_outsidePart_lt hw
      have ih_in := isPatternHeightConstrained_up_dyckEquiv_symm_aux m w.insidePart (by omega)
      have ih_out := isPatternHeightConstrained_up_dyckEquiv_symm_aux m w.outsidePart (by omega)
      rw [hval, isPatternHeightConstrained_archUD,
        ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        ← SkewMotzkinPath.pathHeight_eq_patternHeight_up,
        ← dyckEquiv_symm_nest_val, pathHeight_dyckEquiv_symm, pathHeight_dyckEquiv_symm,
        ih_in, ih_out, isDyckWordPathHeightConstrained_iff (w := w)]
      constructor
      · rintro ⟨hle, hin, hout⟩
        exact Or.inr ⟨hin, hout, hle⟩
      · rintro (rfl | ⟨hin, hout, hle⟩)
        · exact absurd rfl hw
        · exact ⟨hle, hin, hout⟩

/-- `SkewMotzkinPath.dyckEquiv.symm` intertwines `IsDyckWordPathHeightConstrained` with
`IsPatternHeightConstrained [.up]`. -/
@[simp, grind =]
theorem isPatternHeightConstrained_up_dyckEquiv_symm (w : DyckWord) :
    IsPatternHeightConstrained [.up] (SkewMotzkinPath.dyckEquiv.symm w).1 ↔
      IsDyckWordPathHeightConstrained w :=
  isPatternHeightConstrained_up_dyckEquiv_symm_aux w.semilength w le_rfl

/-- `SkewMotzkinPath.dyckEquiv` intertwines `IsPatternHeightConstrained [.up]` with
`IsDyckWordPathHeightConstrained`. -/
@[simp, grind =]
theorem isDyckWordPathHeightConstrained_dyckEquiv (P : {P : SkewMotzkinPath // P.IsDyck}) :
    IsDyckWordPathHeightConstrained (SkewMotzkinPath.dyckEquiv P) ↔
      IsPatternHeightConstrained [.up] P.1 := by
  rw [← isPatternHeightConstrained_up_dyckEquiv_symm (SkewMotzkinPath.dyckEquiv P),
    SkewMotzkinPath.dyckEquiv.symm_apply_apply]

/-- Canonical semilength-preserving and height-preserving bijection between
`DyckConstrainedPath [.up]` and `{w : DyckWord // IsDyckWordPathHeightConstrained w}`
($\mathcal{D}^{h,\ge}$). -/
def dyckConstrainedUpEquiv :
    DyckConstrainedPath [.up] ≃ {w : DyckWord // IsDyckWordPathHeightConstrained w} where
  toFun P := ⟨SkewMotzkinPath.dyckEquiv ⟨P.1, P.2.1⟩,
    (isDyckWordPathHeightConstrained_dyckEquiv ⟨P.1, P.2.1⟩).mpr P.2.2⟩
  invFun w := ⟨(SkewMotzkinPath.dyckEquiv.symm w.1).1,
    ⟨(SkewMotzkinPath.dyckEquiv.symm w.1).2,
      (isPatternHeightConstrained_up_dyckEquiv_symm w.1).mpr w.2⟩⟩
  left_inv P := by
    apply Subtype.ext
    exact congrArg (fun Q : {P : SkewMotzkinPath // P.IsDyck} ↦ Q.1)
      (SkewMotzkinPath.dyckEquiv.symm_apply_apply ⟨P.1, P.2.1⟩)
  right_inv w := Subtype.ext (SkewMotzkinPath.dyckEquiv.apply_symm_apply w.1)

@[simp, grind =]
theorem semilength_dyckConstrainedUpEquiv (P : DyckConstrainedPath [.up]) :
    (dyckConstrainedUpEquiv P).1.semilength = P.1.semilength :=
  SkewMotzkinPath.semilength_dyckEquiv ⟨P.1, P.2.1⟩

@[simp, grind =]
theorem semilength_dyckConstrainedUpEquiv_symm
    (w : {w : DyckWord // IsDyckWordPathHeightConstrained w}) :
    (dyckConstrainedUpEquiv.symm w).1.semilength = w.1.semilength :=
  SkewMotzkinPath.semilength_dyckEquiv_symm w.1

@[simp, grind =]
theorem dyckWordPathHeight_dyckConstrainedUpEquiv (P : DyckConstrainedPath [.up]) :
    dyckWordPathHeight (dyckConstrainedUpEquiv P).1 = P.1.pathHeight :=
  dyckWordPathHeight_dyckEquiv ⟨P.1, P.2.1⟩

/-! ### Generating series, fiber series, intermediate vanishing, and convergence -/

section SublevelPartialSum

/-- For any combinatorial class `(α, ℓ)` with finite size fibers and statistic `s : α → ℕ`, the
`n`-th coefficient of `partialSeriesSum (statFiberSeries R ℓ hfin s) k` counts elements of size `n`
satisfying `s a ≤ k`. -/
theorem coeff_partialSeriesSum_statFiberSeries_eq_card_le {α : Type*} (R : Type*) [Semiring R]
    (ℓ : α → ℕ) (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k n : ℕ) :
    coeff n (partialSeriesSum (statFiberSeries R ℓ hfin s) k) =
      ((((hfin n).toFinset).filter (fun a ↦ s a ≤ k)).card : R) := by
  rw [coeff_partialSeriesSum]
  have hcard : (((hfin n).toFinset).filter (fun a ↦ s a ≤ k)).card =
      ∑ i ∈ Finset.range (k + 1),
        ((((hfin n).toFinset).filter (fun a ↦ s a ≤ k)).filter (fun a ↦ s a = i)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun a ha ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le ha.2))
  have hfilt : ∀ i ∈ Finset.range (k + 1),
      (((hfin n).toFinset).filter (fun a ↦ s a ≤ k)).filter (fun a ↦ s a = i) =
        ((hfin n).toFinset).filter (fun a ↦ s a = i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hfilt i hi, coeff_statFiberSeries]

end SublevelPartialSum

section ConstrainedGeneratingSeries

variable (R : Type*) [Semiring R]

/-- Ordinary generating series
$A(X) = \sum_{P \in \mathcal{D}^{h_\pi,\ge}} X^{\mathrm{semilength}(P)}$ of
`DyckConstrainedPath π` over `R`. -/
noncomputable def dyckConstrainedSeries (π : List SkewMotzkinStep) : R⟦X⟧ :=
  classSeries R (fun P : DyckConstrainedPath π ↦ P.1.semilength) (finite_dyckConstrainedPath π)

/-- Height-`k` fiber generating series
$A_k(X) = \sum_{P \in \mathcal{D}^{h_\pi,\ge},\, h_\pi(P) = k} X^{\mathrm{semilength}(P)}$ of
`DyckConstrainedPath π` over `R`. -/
noncomputable def dyckConstrainedFiberSeries (π : List SkewMotzkinStep) (k : ℕ) : R⟦X⟧ :=
  statFiberSeries R (fun P : DyckConstrainedPath π ↦ P.1.semilength)
    (finite_dyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) k

/-- Ordinary generating series $A(X) = \sum_{P \in \mathcal{M}^{h_\pi,\ge}} X^{|P|}$ of
`MotzkinConstrainedPath π` over `R`. -/
noncomputable def motzkinConstrainedSeries (π : List SkewMotzkinStep) : R⟦X⟧ :=
  classSeries R (fun P : MotzkinConstrainedPath π ↦ P.1.length) (finite_motzkinConstrainedPath π)

/-- Height-`k` fiber generating series
$A_k(X) = \sum_{P \in \mathcal{M}^{h_\pi,\ge},\, h_\pi(P) = k} X^{|P|}$ of
`MotzkinConstrainedPath π` over `R`. -/
noncomputable def motzkinConstrainedFiberSeries (π : List SkewMotzkinStep) (k : ℕ) : R⟦X⟧ :=
  statFiberSeries R (fun P : MotzkinConstrainedPath π ↦ P.1.length)
    (finite_motzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) k

/-- Ordinary generating series
$A(X) = \sum_{P \in \mathcal{SD}^{h_\pi,\ge}} X^{\mathrm{semilength}(P)}$ of
`SkewDyckConstrainedPath π` over `R`. -/
noncomputable def skewDyckConstrainedSeries (π : List SkewMotzkinStep) : R⟦X⟧ :=
  classSeries R (fun P : SkewDyckConstrainedPath π ↦ P.1.semilength)
    (finite_skewDyckConstrainedPath π)

/-- Height-`k` fiber generating series
$A_k(X) = \sum_{P \in \mathcal{SD}^{h_\pi,\ge},\, h_\pi(P) = k} X^{\mathrm{semilength}(P)}$ of
`SkewDyckConstrainedPath π` over `R`. -/
noncomputable def skewDyckConstrainedFiberSeries (π : List SkewMotzkinStep) (k : ℕ) : R⟦X⟧ :=
  statFiberSeries R (fun P : SkewDyckConstrainedPath π ↦ P.1.semilength)
    (finite_skewDyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) k

/-- Ordinary generating series $A(X) = \sum_{P \in \mathcal{SM}^{h_\pi,\ge}} X^{|P|}$ of
`SkewMotzkinConstrainedPath π` over `R`. -/
noncomputable def skewMotzkinConstrainedSeries (π : List SkewMotzkinStep) : R⟦X⟧ :=
  classSeries R (fun P : SkewMotzkinConstrainedPath π ↦ P.1.length)
    (finite_skewMotzkinConstrainedPath π)

/-- Height-`k` fiber generating series
$A_k(X) = \sum_{P \in \mathcal{SM}^{h_\pi,\ge},\, h_\pi(P) = k} X^{|P|}$ of
`SkewMotzkinConstrainedPath π` over `R`. -/
noncomputable def skewMotzkinConstrainedFiberSeries (π : List SkewMotzkinStep) (k : ℕ) : R⟦X⟧ :=
  statFiberSeries R (fun P : SkewMotzkinConstrainedPath π ↦ P.1.length)
    (finite_skewMotzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) k

/-- Definitional unfolding of `dyckConstrainedSeries`. -/
theorem dyckConstrainedSeries_def (π : List SkewMotzkinStep) :
    dyckConstrainedSeries R π =
      classSeries R (fun P : DyckConstrainedPath π ↦ P.1.semilength)
        (finite_dyckConstrainedPath π) := rfl

/-- Definitional unfolding of `dyckConstrainedFiberSeries`. -/
theorem dyckConstrainedFiberSeries_def (π : List SkewMotzkinStep) (k : ℕ) :
    dyckConstrainedFiberSeries R π k =
      statFiberSeries R (fun P : DyckConstrainedPath π ↦ P.1.semilength)
        (finite_dyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) k := rfl

/-- Definitional unfolding of `motzkinConstrainedSeries`. -/
theorem motzkinConstrainedSeries_def (π : List SkewMotzkinStep) :
    motzkinConstrainedSeries R π =
      classSeries R (fun P : MotzkinConstrainedPath π ↦ P.1.length)
        (finite_motzkinConstrainedPath π) := rfl

/-- Definitional unfolding of `motzkinConstrainedFiberSeries`. -/
theorem motzkinConstrainedFiberSeries_def (π : List SkewMotzkinStep) (k : ℕ) :
    motzkinConstrainedFiberSeries R π k =
      statFiberSeries R (fun P : MotzkinConstrainedPath π ↦ P.1.length)
        (finite_motzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) k := rfl

/-- Definitional unfolding of `skewDyckConstrainedSeries`. -/
theorem skewDyckConstrainedSeries_def (π : List SkewMotzkinStep) :
    skewDyckConstrainedSeries R π =
      classSeries R (fun P : SkewDyckConstrainedPath π ↦ P.1.semilength)
        (finite_skewDyckConstrainedPath π) := rfl

/-- Definitional unfolding of `skewDyckConstrainedFiberSeries`. -/
theorem skewDyckConstrainedFiberSeries_def (π : List SkewMotzkinStep) (k : ℕ) :
    skewDyckConstrainedFiberSeries R π k =
      statFiberSeries R (fun P : SkewDyckConstrainedPath π ↦ P.1.semilength)
        (finite_skewDyckConstrainedPath π) (fun P ↦ P.1.patternHeight π) k := rfl

/-- Definitional unfolding of `skewMotzkinConstrainedSeries`. -/
theorem skewMotzkinConstrainedSeries_def (π : List SkewMotzkinStep) :
    skewMotzkinConstrainedSeries R π =
      classSeries R (fun P : SkewMotzkinConstrainedPath π ↦ P.1.length)
        (finite_skewMotzkinConstrainedPath π) := rfl

/-- Definitional unfolding of `skewMotzkinConstrainedFiberSeries`. -/
theorem skewMotzkinConstrainedFiberSeries_def (π : List SkewMotzkinStep) (k : ℕ) :
    skewMotzkinConstrainedFiberSeries R π k =
      statFiberSeries R (fun P : SkewMotzkinConstrainedPath π ↦ P.1.length)
        (finite_skewMotzkinConstrainedPath π) (fun P ↦ P.1.patternHeight π) k := rfl

@[simp, grind =]
theorem coeff_dyckConstrainedSeries (π : List SkewMotzkinStep) (n : ℕ) :
    coeff n (dyckConstrainedSeries R π) =
      (((finite_dyckConstrainedPath π n).toFinset).card : R) :=
  coeff_classSeries R _ _ n

@[simp, grind =]
theorem coeff_dyckConstrainedFiberSeries (π : List SkewMotzkinStep) (k n : ℕ) :
    coeff n (dyckConstrainedFiberSeries R π k) =
      ((((finite_dyckConstrainedPath π n).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k)).card : R) :=
  coeff_statFiberSeries R _ _ _ k n

@[simp, grind =]
theorem coeff_motzkinConstrainedSeries (π : List SkewMotzkinStep) (n : ℕ) :
    coeff n (motzkinConstrainedSeries R π) =
      (((finite_motzkinConstrainedPath π n).toFinset).card : R) :=
  coeff_classSeries R _ _ n

@[simp, grind =]
theorem coeff_motzkinConstrainedFiberSeries (π : List SkewMotzkinStep) (k n : ℕ) :
    coeff n (motzkinConstrainedFiberSeries R π k) =
      ((((finite_motzkinConstrainedPath π n).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k)).card : R) :=
  coeff_statFiberSeries R _ _ _ k n

@[simp, grind =]
theorem coeff_skewDyckConstrainedSeries (π : List SkewMotzkinStep) (n : ℕ) :
    coeff n (skewDyckConstrainedSeries R π) =
      (((finite_skewDyckConstrainedPath π n).toFinset).card : R) :=
  coeff_classSeries R _ _ n

@[simp, grind =]
theorem coeff_skewDyckConstrainedFiberSeries (π : List SkewMotzkinStep) (k n : ℕ) :
    coeff n (skewDyckConstrainedFiberSeries R π k) =
      ((((finite_skewDyckConstrainedPath π n).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k)).card : R) :=
  coeff_statFiberSeries R _ _ _ k n

@[simp, grind =]
theorem coeff_skewMotzkinConstrainedSeries (π : List SkewMotzkinStep) (n : ℕ) :
    coeff n (skewMotzkinConstrainedSeries R π) =
      (((finite_skewMotzkinConstrainedPath π n).toFinset).card : R) :=
  coeff_classSeries R _ _ n

@[simp, grind =]
theorem coeff_skewMotzkinConstrainedFiberSeries (π : List SkewMotzkinStep) (k n : ℕ) :
    coeff n (skewMotzkinConstrainedFiberSeries R π k) =
      ((((finite_skewMotzkinConstrainedPath π n).toFinset).filter
        (fun P ↦ P.1.patternHeight π = k)).card : R) :=
  coeff_statFiberSeries R _ _ _ k n

variable {R}

@[simp] theorem map_dyckConstrainedSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) :
    map φ (dyckConstrainedSeries R π) = dyckConstrainedSeries S π :=
  map_classSeries φ _ _
@[simp] theorem map_dyckConstrainedFiberSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) (k : ℕ) :
    map φ (dyckConstrainedFiberSeries R π k) = dyckConstrainedFiberSeries S π k :=
  map_statFiberSeries φ _ _ _ k
@[simp] theorem map_motzkinConstrainedSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) :
    map φ (motzkinConstrainedSeries R π) = motzkinConstrainedSeries S π :=
  map_classSeries φ _ _
@[simp] theorem map_motzkinConstrainedFiberSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) (k : ℕ) :
    map φ (motzkinConstrainedFiberSeries R π k) = motzkinConstrainedFiberSeries S π k :=
  map_statFiberSeries φ _ _ _ k
@[simp] theorem map_skewDyckConstrainedSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) :
    map φ (skewDyckConstrainedSeries R π) = skewDyckConstrainedSeries S π :=
  map_classSeries φ _ _
@[simp] theorem map_skewDyckConstrainedFiberSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) (k : ℕ) :
    map φ (skewDyckConstrainedFiberSeries R π k) = skewDyckConstrainedFiberSeries S π k :=
  map_statFiberSeries φ _ _ _ k
@[simp] theorem map_skewMotzkinConstrainedSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) :
    map φ (skewMotzkinConstrainedSeries R π) = skewMotzkinConstrainedSeries S π :=
  map_classSeries φ _ _
@[simp] theorem map_skewMotzkinConstrainedFiberSeries {S : Type*} [Semiring S] (φ : R →+* S)
    (π : List SkewMotzkinStep) (k : ℕ) :
    map φ (skewMotzkinConstrainedFiberSeries R π k) = skewMotzkinConstrainedFiberSeries S π k :=
  map_statFiberSeries φ _ _ _ k

variable (R)

/-- Intermediate fiber vanishing for Dyck constrained paths: `dyckConstrainedFiberSeries R π k = 0`
whenever `1 ≤ k` and `k < patternAmplitude π`. -/
theorem dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude {π : List SkewMotzkinStep}
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < patternAmplitude π) :
    dyckConstrainedFiberSeries R π k = 0 := by
  ext n; rw [coeff_dyckConstrainedFiberSeries, map_zero]
  simp [Finset.filter_eq_empty_iff.mpr fun _ _ ↦
    SkewMotzkinPath.patternHeight_ne_of_lt_patternAmplitude hk1 hkr]

/-- Intermediate fiber vanishing for Motzkin constrained paths:
`motzkinConstrainedFiberSeries R π k = 0` whenever `1 ≤ k` and `k < patternAmplitude π`. -/
theorem motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude {π : List SkewMotzkinStep}
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < patternAmplitude π) :
    motzkinConstrainedFiberSeries R π k = 0 := by
  ext n; rw [coeff_motzkinConstrainedFiberSeries, map_zero]
  simp [Finset.filter_eq_empty_iff.mpr fun _ _ ↦
    SkewMotzkinPath.patternHeight_ne_of_lt_patternAmplitude hk1 hkr]

/-- Intermediate fiber vanishing for skew Dyck constrained paths:
`skewDyckConstrainedFiberSeries R π k = 0` whenever `1 ≤ k` and `k < patternAmplitude π`. -/
theorem skewDyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude {π : List SkewMotzkinStep}
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < patternAmplitude π) :
    skewDyckConstrainedFiberSeries R π k = 0 := by
  ext n; rw [coeff_skewDyckConstrainedFiberSeries, map_zero]
  simp [Finset.filter_eq_empty_iff.mpr fun _ _ ↦
    SkewMotzkinPath.patternHeight_ne_of_lt_patternAmplitude hk1 hkr]

/-- Intermediate fiber vanishing for skew Motzkin constrained paths:
`skewMotzkinConstrainedFiberSeries R π k = 0` whenever `1 ≤ k` and `k < patternAmplitude π`. -/
theorem skewMotzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude
    {π : List SkewMotzkinStep} {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < patternAmplitude π) :
    skewMotzkinConstrainedFiberSeries R π k = 0 := by
  ext n; rw [coeff_skewMotzkinConstrainedFiberSeries, map_zero]
  simp [Finset.filter_eq_empty_iff.mpr fun _ _ ↦
    SkewMotzkinPath.patternHeight_ne_of_lt_patternAmplitude hk1 hkr]

/-- Coefficientwise stabilization of partial sums of `dyckConstrainedFiberSeries` to
`dyckConstrainedSeries`. -/
theorem exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq (π : List SkewMotzkinStep)
    (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      coeff n (partialSeriesSum (dyckConstrainedFiberSeries R π) k) =
        coeff n (dyckConstrainedSeries R π) :=
  exists_coeff_partialSeriesSum_statFiberSeries_eq R _ (finite_dyckConstrainedPath π) _ n

/-- Coefficientwise stabilization of partial sums of `motzkinConstrainedFiberSeries` to
`motzkinConstrainedSeries`. -/
theorem exists_coeff_partialSeriesSum_motzkinConstrainedFiberSeries_eq (π : List SkewMotzkinStep)
    (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      coeff n (partialSeriesSum (motzkinConstrainedFiberSeries R π) k) =
        coeff n (motzkinConstrainedSeries R π) :=
  exists_coeff_partialSeriesSum_statFiberSeries_eq R _ (finite_motzkinConstrainedPath π) _ n

/-- Coefficientwise stabilization of partial sums of `skewDyckConstrainedFiberSeries` to
`skewDyckConstrainedSeries`. -/
theorem exists_coeff_partialSeriesSum_skewDyckConstrainedFiberSeries_eq (π : List SkewMotzkinStep)
    (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      coeff n (partialSeriesSum (skewDyckConstrainedFiberSeries R π) k) =
        coeff n (skewDyckConstrainedSeries R π) :=
  exists_coeff_partialSeriesSum_statFiberSeries_eq R _ (finite_skewDyckConstrainedPath π) _ n

/-- Coefficientwise stabilization of partial sums of `skewMotzkinConstrainedFiberSeries` to
`skewMotzkinConstrainedSeries`. -/
theorem exists_coeff_partialSeriesSum_skewMotzkinConstrainedFiberSeries_eq
    (π : List SkewMotzkinStep) (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      coeff n (partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) k) =
        coeff n (skewMotzkinConstrainedSeries R π) :=
  exists_coeff_partialSeriesSum_statFiberSeries_eq R _ (finite_skewMotzkinConstrainedPath π) _ n

section ConstrainedGeneratingSeriesWithPiTopology

open scoped PowerSeries.WithPiTopology

variable [TopologicalSpace R]

/-- In `PowerSeries.WithPiTopology`, `partialSeriesSum (dyckConstrainedFiberSeries R π)` converges
to `dyckConstrainedSeries R π`. -/
theorem tendsto_partialSeriesSum_dyckConstrainedFiberSeries (π : List SkewMotzkinStep) :
    Filter.Tendsto (partialSeriesSum (dyckConstrainedFiberSeries R π))
      Filter.atTop (nhds (dyckConstrainedSeries R π)) :=
  tendsto_partialSeriesSum_statFiberSeries R _ (finite_dyckConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `dyckConstrainedFiberSeries R π` has infinite sum
`dyckConstrainedSeries R π`. -/
theorem hasSum_dyckConstrainedFiberSeries (π : List SkewMotzkinStep) :
    HasSum (dyckConstrainedFiberSeries R π) (dyckConstrainedSeries R π) :=
  hasSum_statFiberSeries R _ (finite_dyckConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `partialSeriesSum (motzkinConstrainedFiberSeries R π)`
converges to `motzkinConstrainedSeries R π`. -/
theorem tendsto_partialSeriesSum_motzkinConstrainedFiberSeries (π : List SkewMotzkinStep) :
    Filter.Tendsto (partialSeriesSum (motzkinConstrainedFiberSeries R π))
      Filter.atTop (nhds (motzkinConstrainedSeries R π)) :=
  tendsto_partialSeriesSum_statFiberSeries R _ (finite_motzkinConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `motzkinConstrainedFiberSeries R π` has infinite sum
`motzkinConstrainedSeries R π`. -/
theorem hasSum_motzkinConstrainedFiberSeries (π : List SkewMotzkinStep) :
    HasSum (motzkinConstrainedFiberSeries R π) (motzkinConstrainedSeries R π) :=
  hasSum_statFiberSeries R _ (finite_motzkinConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `partialSeriesSum (skewDyckConstrainedFiberSeries R π)`
converges to `skewDyckConstrainedSeries R π`. -/
theorem tendsto_partialSeriesSum_skewDyckConstrainedFiberSeries (π : List SkewMotzkinStep) :
    Filter.Tendsto (partialSeriesSum (skewDyckConstrainedFiberSeries R π))
      Filter.atTop (nhds (skewDyckConstrainedSeries R π)) :=
  tendsto_partialSeriesSum_statFiberSeries R _ (finite_skewDyckConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `skewDyckConstrainedFiberSeries R π` has infinite sum
`skewDyckConstrainedSeries R π`. -/
theorem hasSum_skewDyckConstrainedFiberSeries (π : List SkewMotzkinStep) :
    HasSum (skewDyckConstrainedFiberSeries R π) (skewDyckConstrainedSeries R π) :=
  hasSum_statFiberSeries R _ (finite_skewDyckConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `partialSeriesSum (skewMotzkinConstrainedFiberSeries R π)`
converges to `skewMotzkinConstrainedSeries R π`. -/
theorem tendsto_partialSeriesSum_skewMotzkinConstrainedFiberSeries (π : List SkewMotzkinStep) :
    Filter.Tendsto (partialSeriesSum (skewMotzkinConstrainedFiberSeries R π))
      Filter.atTop (nhds (skewMotzkinConstrainedSeries R π)) :=
  tendsto_partialSeriesSum_statFiberSeries R _ (finite_skewMotzkinConstrainedPath π) _

/-- In `PowerSeries.WithPiTopology`, `skewMotzkinConstrainedFiberSeries R π` has infinite sum
`skewMotzkinConstrainedSeries R π`. -/
theorem hasSum_skewMotzkinConstrainedFiberSeries (π : List SkewMotzkinStep) :
    HasSum (skewMotzkinConstrainedFiberSeries R π) (skewMotzkinConstrainedSeries R π) :=
  hasSum_statFiberSeries R _ (finite_skewMotzkinConstrainedPath π) _

end ConstrainedGeneratingSeriesWithPiTopology

end ConstrainedGeneratingSeries

end Papers.arxiv_2110_02831
