module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Hennings, Milena Petkovic, Tom
   Streubel, "On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization
   and Simulation of Regulating Valves in Gas Networks", arXiv:2112.09622,
   https://arxiv.org/abs/2112.09622. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09622.StablePushing

/-!
# Stable-Pushing Target Value Combinations and Active-Mode Reduction

Formalizes the 15-row table of stable-pushing target value combinations (`Θ = Θ^ac ∪ Θ^op ∪ Θ^cl`),
its completeness for perfectly adjusted non-check-valve-closed regulator states, weak MILP
target-value combination constraints `CombiTVConstraints`, active-mode reduction to open and closed
combinations at zero tolerance (`ε = 0`), mode-covering corollaries, and `ε > 0` sharpness.

## Main declarations

- **Combination sets & table completeness**: `StaPushCombi`, `staPushActive`, `staPushOpen`,
  `staPushClosed`, `staPushAll`, `StaPushCombi.IsCompatible`, `mem_staPushActive_iff`,
  `mem_staPushOpen_iff`, `mem_staPushClosed_iff`, `mem_staPushAll_iff`,
  `disjoint_staPushActive_staPushOpen`, `disjoint_staPushActive_staPushClosed`,
  `disjoint_staPushOpen_staPushClosed`, `card_staPushActive`, `card_staPushOpen`,
  `card_staPushClosed`, `card_staPushAll`, `exists_staPushAll_of_perfectlyAdjusted`.
- **Weak MILP constraints & active-mode reduction**: `CombiTVConstraints`,
  `exists_open_closed_combi_of_active`, `exists_basicFeasible_open_of_active`,
  `exists_basicFeasible_closed_of_active`, `not_exists_open_closed_combi_of_pos_eps`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2112.09622v1`, 2021-12-17):
- Section 5.2 (Table 2, lines 574--621): `StaPushCombi`, `staPushActive`, `staPushOpen`,
  `staPushClosed`, `staPushAll`, `exists_staPushAll_of_perfectlyAdjusted`.
- Section 5.3 (Theorem 5.4, lines 622--658): `CombiTVConstraints`,
  `exists_open_closed_combi_of_active`, and `ε > 0` sharpness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Stable-pushing combinations and active-mode reduction -/

section StablePushingCombinations

/-- A pair `(stable, pushing)` in the stable-pushing configuration table, where `stable = none`
encodes `-` (no stable target value) for boundary open and closed modes. -/
@[ext]
structure StaPushCombi where
  /-- Optional higher-priority stable target value (`none` for open/closed modes). -/
  stable : Option TargetValueType
  /-- Highest-priority violated pushing target value. -/
  pushing : TargetValueType
  deriving DecidableEq, Repr

/-- The nine active stable-pushing target value combinations (`Θ^ac`). -/
@[expose] def staPushActive : Finset StaPushCombi :=
  { ⟨some .maxQ, .minQ⟩, ⟨some .minPin, .maxPin⟩, ⟨some .minPin, .minPout⟩,
    ⟨some .minPin, .minQ⟩, ⟨some .maxPin, .maxQ⟩, ⟨some .maxPout, .maxPin⟩,
    ⟨some .maxPout, .minPout⟩, ⟨some .maxPout, .minQ⟩, ⟨some .minPout, .maxQ⟩ }

/-- Unfolding lemma for `staPushActive`. -/
lemma staPushActive_def :
    staPushActive =
      { ⟨some .maxQ, .minQ⟩, ⟨some .minPin, .maxPin⟩, ⟨some .minPin, .minPout⟩,
        ⟨some .minPin, .minQ⟩, ⟨some .maxPin, .maxQ⟩, ⟨some .maxPout, .maxPin⟩,
        ⟨some .maxPout, .minPout⟩, ⟨some .maxPout, .minQ⟩, ⟨some .minPout, .maxQ⟩ } := by rfl

/-- The three open-mode stable-pushing target value combinations (`Θ^op`). -/
@[expose] def staPushOpen : Finset StaPushCombi :=
  { ⟨none, .maxPin⟩, ⟨none, .minPout⟩, ⟨none, .minQ⟩ }
/-- Unfolding lemma for `staPushOpen`. -/
lemma staPushOpen_def : staPushOpen = { ⟨none, .maxPin⟩, ⟨none, .minPout⟩, ⟨none, .minQ⟩ } := by rfl

/-- The three closed-mode stable-pushing target value combinations (`Θ^cl`). -/
@[expose] def staPushClosed : Finset StaPushCombi :=
  { ⟨none, .minPin⟩, ⟨none, .maxPout⟩, ⟨none, .maxQ⟩ }
/-- Unfolding lemma for `staPushClosed`. -/
lemma staPushClosed_def :
    staPushClosed = { ⟨none, .minPin⟩, ⟨none, .maxPout⟩, ⟨none, .maxQ⟩ } := by rfl

/-- The union `Θ = Θ^ac ∪ Θ^op ∪ Θ^cl` of all 15 stable-pushing target value combinations. -/
@[expose] def staPushAll : Finset StaPushCombi := staPushActive ∪ staPushOpen ∪ staPushClosed

/-- Unfolding lemma for `staPushAll`. -/
lemma staPushAll_def : staPushAll = staPushActive ∪ staPushOpen ∪ staPushClosed := by rfl

/-- Compatibility of a combination `c` with `existing`: its pushing and (if present) stable target
value types belong to `existing`. -/
def StaPushCombi.IsCompatible (existing : Finset TargetValueType) (c : StaPushCombi) : Prop :=
  c.pushing ∈ existing ∧ ∀ u, c.stable = some u → u ∈ existing

/-- Unfolding lemma for `StaPushCombi.IsCompatible`. -/
lemma StaPushCombi.isCompatible_def (existing : Finset TargetValueType) (c : StaPushCombi) :
    c.IsCompatible existing =
      (c.pushing ∈ existing ∧ ∀ u, c.stable = some u → u ∈ existing) := by rfl

@[simp, grind =]
lemma StaPushCombi.isCompatible_iff (existing : Finset TargetValueType) (c : StaPushCombi) :
    c.IsCompatible existing ↔
      c.pushing ∈ existing ∧ ∀ u, c.stable = some u → u ∈ existing := by rfl

/-- Membership in `staPushActive` characterizes pairs `(some u, v)` where `u` has strictly higher
priority and opposite control direction compared to `v`. -/
theorem mem_staPushActive_iff (c : StaPushCombi) :
    c ∈ staPushActive ↔ ∃ u, c.stable = some u ∧
      c.pushing.priority < u.priority ∧ u.direction ≠ c.pushing.direction := by
  rcases c with ⟨uOpt, v⟩; rcases uOpt with _ | u
  · simp [staPushActive_def]
  · cases u <;> cases v <;> simp [staPushActive_def]

/-- Membership in `staPushOpen` characterizes pairs `(none, v)` with opening `v`. -/
theorem mem_staPushOpen_iff (c : StaPushCombi) :
    c ∈ staPushOpen ↔ c.stable = none ∧ c.pushing.direction = .opening := by
  rcases c with ⟨uOpt, v⟩; rcases uOpt with _ | u
  · cases v <;> simp [staPushOpen_def]
  · simp [staPushOpen_def]

/-- Membership in `staPushClosed` characterizes pairs `(none, v)` with closing `v`. -/
theorem mem_staPushClosed_iff (c : StaPushCombi) :
    c ∈ staPushClosed ↔ c.stable = none ∧ c.pushing.direction = .closing := by
  rcases c with ⟨uOpt, v⟩; rcases uOpt with _ | u
  · cases v <;> simp [staPushClosed_def]
  · simp [staPushClosed_def]

/-- Membership in `staPushAll` decomposes into `staPushActive ∨ staPushOpen ∨ staPushClosed`. -/
theorem mem_staPushAll_iff (c : StaPushCombi) :
    c ∈ staPushAll ↔ c ∈ staPushActive ∨ c ∈ staPushOpen ∨ c ∈ staPushClosed := by
  cases c
  simp only [staPushAll_def, Finset.mem_union, or_assoc]

/-- Active and open combinations are disjoint. -/
theorem disjoint_staPushActive_staPushOpen : Disjoint staPushActive staPushOpen := by
  rw [Finset.disjoint_left]; intro c hcA hcO
  obtain ⟨_, hu, _⟩ := (mem_staPushActive_iff c).mp hcA
  simp [((mem_staPushOpen_iff c).mp hcO).1] at hu

/-- Active and closed combinations are disjoint. -/
theorem disjoint_staPushActive_staPushClosed : Disjoint staPushActive staPushClosed := by
  rw [Finset.disjoint_left]; intro c hcA hcC
  obtain ⟨_, hu, _⟩ := (mem_staPushActive_iff c).mp hcA
  simp [((mem_staPushClosed_iff c).mp hcC).1] at hu

/-- Open and closed combinations are disjoint. -/
theorem disjoint_staPushOpen_staPushClosed : Disjoint staPushOpen staPushClosed := by
  rw [Finset.disjoint_left]; intro c hcO hcC
  have h1 := ((mem_staPushOpen_iff c).mp hcO).2
  have h2 := ((mem_staPushClosed_iff c).mp hcC).2
  simp [h1] at h2

/-- There are exactly 9 active stable-pushing combinations. -/
theorem card_staPushActive : staPushActive.card = 9 := by rw [staPushActive_def]; decide
/-- There are exactly 3 open-mode stable-pushing combinations. -/
theorem card_staPushOpen : staPushOpen.card = 3 := by rw [staPushOpen_def]; decide
/-- There are exactly 3 closed-mode stable-pushing combinations. -/
theorem card_staPushClosed : staPushClosed.card = 3 := by rw [staPushClosed_def]; decide
/-- There are exactly 15 stable-pushing combinations in total. -/
theorem card_staPushAll : staPushAll.card = 15 := by
  rw [staPushAll_def]
  have h12 : Disjoint (staPushActive ∪ staPushOpen) staPushClosed :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_staPushActive_staPushClosed, disjoint_staPushOpen_staPushClosed⟩
  rw [Finset.card_union_of_disjoint h12,
    Finset.card_union_of_disjoint disjoint_staPushActive_staPushOpen,
    card_staPushActive, card_staPushOpen, card_staPushClosed]

/-- Weak MILP target-value constraints implied by a combination `c` at tolerance `ε`:
the stable target value (if any) is `ε`-tight, the pushing target value is weakly violated, and
every distinct higher-priority existing target value is weakly satisfied. -/
def CombiTVConstraints (existing : Finset TargetValueType) (c : StaPushCombi)
    (ε : ℝ) (tv : TargetValueType → ℝ) (s : OperationPoint) : Prop :=
  (∀ u, c.stable = some u → u ∈ existing → IsEpsTight ε tv s u) ∧
    (c.pushing ∈ existing → IsWeaklyViolated tv s c.pushing) ∧
    (∀ x ∈ existing, c.stable ≠ some x → c.pushing.priority < x.priority →
      IsWeaklySatisfied tv s x)

/-- Unfolding lemma for `CombiTVConstraints`. -/
lemma combiTVConstraints_def (existing : Finset TargetValueType) (c : StaPushCombi)
    (ε : ℝ) (tv : TargetValueType → ℝ) (s : OperationPoint) :
    CombiTVConstraints existing c ε tv s =
      ((∀ u, c.stable = some u → u ∈ existing → IsEpsTight ε tv s u) ∧
        (c.pushing ∈ existing → IsWeaklyViolated tv s c.pushing) ∧
        (∀ x ∈ existing, c.stable ≠ some x → c.pushing.priority < x.priority →
          IsWeaklySatisfied tv s x)) := by rfl

@[simp, grind =]
lemma combiTVConstraints_iff (existing : Finset TargetValueType) (c : StaPushCombi)
    (ε : ℝ) (tv : TargetValueType → ℝ) (s : OperationPoint) :
    CombiTVConstraints existing c ε tv s ↔
      (∀ u, c.stable = some u → u ∈ existing → IsEpsTight ε tv s u) ∧
        (c.pushing ∈ existing → IsWeaklyViolated tv s c.pushing) ∧ (∀ x ∈ existing,
          c.stable ≠ some x → c.pushing.priority < x.priority → IsWeaklySatisfied tv s x) :=
  by rfl

/-- Completeness of the 15-element table `staPushAll` for perfectly adjusted non-check-valve-closed
states: when finite target values agree with `tv` (allowing `tvExt .minQ = ⊤` represented by
`(R.curve o₀).flow ≤ tv .minQ`), some compatible combination `c ∈ staPushAll` satisfies
`CombiTVConstraints existing c 0 tv (R.curve o₀)` with boundary modes matching `o₀ = 1` and
`o₀ = 0`. -/
theorem exists_staPushAll_of_perfectlyAdjusted
    {R : RegulatorResponse} {existing : Finset TargetValueType}
    {tvExt : TargetValueType → WithTop ℝ} {tv : TargetValueType → ℝ}
    {o₀ : ℝ} {pPush : TargetValueType}
    (hCM : R.IsContinuousMonotone) (hPerf : IsPerfectlyAdjusted R existing tvExt o₀ pPush)
    (hNotCv : (R.curve o₀).IsNotCheckValveClosed)
    (hAgree : ∀ x ∈ existing, tvExt x = (tv x : WithTop ℝ) ∨
      (tvExt x = ⊤ ∧ x = .minQ ∧ (R.curve o₀).flow ≤ tv .minQ)) :
    ∃ c ∈ staPushAll, c.IsCompatible existing ∧
      CombiTVConstraints existing c 0 tv (R.curve o₀) ∧
      (c ∈ staPushOpen → o₀ = 1) ∧ (c ∈ staPushClosed → o₀ = 0) := by
  have hPush := ((isPerfectlyAdjusted_iff _ _ _ _ _).mp hPerf).2.1
  have hpMem : pPush ∈ existing := ((isPushingTargetValue_iff _ _ _ _).mp hPush).1
  have hpViol : IsTVViolated tvExt (R.curve o₀) pPush :=
    ((isPushingTargetValue_iff _ _ _ _).mp hPush).2.1
  have hpWeakViol : IsWeaklyViolated tv (R.curve o₀) pPush := by
    rcases hAgree pPush hpMem with hcoe | ⟨_, rfl, hqle⟩
    · rw [isTVViolated_iff_lt, hcoe] at hpViol
      rw [isWeaklyViolated_iff]
      cases hlb : pPush.isLowerBound <;>
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, WithTop.coe_lt_coe] at hpViol ⊢ <;>
        exact hpViol.le
    · rw [isWeaklyViolated_iff]; simpa using hqle
  have hHigherWeakSat : ∀ x ∈ existing, pPush.priority < x.priority →
      IsWeaklySatisfied tv (R.curve o₀) x := fun x hxMem hgt ↦ by
    have hSat := hPush.higher_priority_isTVSatisfied hxMem hgt
    have hxNeMinQ : x ≠ .minQ := fun hEq ↦ by
      subst hEq; linarith [TargetValueType.minQ_priority_le pPush]
    rcases hAgree x hxMem with hcoe | ⟨_, hEq, _⟩
    · rw [isTVSatisfied_iff, hcoe] at hSat
      rw [isWeaklySatisfied_iff]
      cases hlb : x.isLowerBound <;>
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, WithTop.coe_le_coe] at hSat ⊢ <;>
        exact hSat
    · exact absurd hEq hxNeMinQ
  rcases regulatorStateCharacterization_of_not_checkValve hCM hPerf hNotCv with
    ⟨τ, hτMem, hτPrio, hτDir, hτTight⟩ | ⟨rfl, hOpenDir⟩ | ⟨rfl, hCloseDir⟩
  · have hτNeMinQ : τ ≠ .minQ := fun hEq ↦ by
      subst hEq; linarith [TargetValueType.minQ_priority_le pPush]
    have hτEq : tv τ = (R.curve o₀).eval τ := by
      rcases hAgree τ hτMem with hcoe | ⟨_, hEq, _⟩
      · rw [isTVTight_iff, hcoe, WithTop.coe_inj] at hτTight; exact hτTight
      · exact absurd hEq hτNeMinQ
    let c : StaPushCombi := ⟨some τ, pPush⟩
    have hcA : c ∈ staPushActive := (mem_staPushActive_iff c).mpr ⟨τ, rfl, hτPrio, hτDir⟩
    refine ⟨c, (mem_staPushAll_iff c).mpr (Or.inl hcA),
      ⟨hpMem, fun u hu ↦ (Option.some.inj hu) ▸ hτMem⟩, ?_,
      fun hcO ↦ absurd hcO (Finset.disjoint_left.mp disjoint_staPushActive_staPushOpen hcA),
      fun hcC ↦ absurd hcC (Finset.disjoint_left.mp disjoint_staPushActive_staPushClosed hcA)⟩
    rw [combiTVConstraints_iff]
    refine ⟨fun u hu _ ↦ ?_, fun _ ↦ hpWeakViol, fun x hxMem _ hgt ↦ hHigherWeakSat x hxMem hgt⟩
    have huEq : u = τ := Option.some.inj hu.symm
    subst huEq; exact (isEpsTight_zero_iff_eq tv (R.curve o₀) u).mpr hτEq
  · let c : StaPushCombi := ⟨none, pPush⟩
    have hcO : c ∈ staPushOpen := (mem_staPushOpen_iff c).mpr ⟨rfl, hOpenDir⟩
    refine ⟨c, (mem_staPushAll_iff c).mpr (Or.inr (Or.inl hcO)),
      ⟨hpMem, fun _ h ↦ by simp [c] at h⟩, ?_, fun _ ↦ rfl,
      fun hcC ↦ absurd hcC (Finset.disjoint_left.mp disjoint_staPushOpen_staPushClosed hcO)⟩
    rw [combiTVConstraints_iff]
    exact ⟨fun _ h _ ↦ by simp [c] at h, fun _ ↦ hpWeakViol,
      fun x hxMem _ hgt ↦ hHigherWeakSat x hxMem hgt⟩
  · let c : StaPushCombi := ⟨none, pPush⟩
    have hcC : c ∈ staPushClosed := (mem_staPushClosed_iff c).mpr ⟨rfl, hCloseDir⟩
    refine ⟨c, (mem_staPushAll_iff c).mpr (Or.inr (Or.inr hcC)),
      ⟨hpMem, fun _ h ↦ by simp [c] at h⟩, ?_,
      fun hcO ↦ absurd hcC (Finset.disjoint_left.mp disjoint_staPushOpen_staPushClosed hcO),
      fun _ ↦ rfl⟩
    rw [combiTVConstraints_iff]
    exact ⟨fun _ h _ ↦ by simp [c] at h, fun _ ↦ hpWeakViol,
      fun x hxMem _ hgt ↦ hHigherWeakSat x hxMem hgt⟩

/-- Active-mode reduction at zero tolerance (`ε = 0`): any `(tv, s)` satisfying the constraints of
an active combination `c₁` also satisfies the constraints of both an open-mode combination `c₂` and
a closed-mode combination `c₃`, whose distinct pushing target values equal `c₁`'s stable and
pushing target values. -/
theorem exists_open_closed_combi_of_active
    {existing : Finset TargetValueType} {c₁ : StaPushCombi}
    {tv : TargetValueType → ℝ} {s : OperationPoint}
    (hc₁ : c₁ ∈ staPushActive) (hComp : c₁.IsCompatible existing)
    (hCon : CombiTVConstraints existing c₁ 0 tv s) :
    ∃ c₂ ∈ staPushOpen, ∃ c₃ ∈ staPushClosed,
      c₂.IsCompatible existing ∧ c₃.IsCompatible existing ∧
      CombiTVConstraints existing c₂ 0 tv s ∧ CombiTVConstraints existing c₃ 0 tv s ∧
      c₂.pushing ≠ c₃.pushing ∧ ∃ u : TargetValueType, c₁.stable = some u ∧
        ({c₂.pushing, c₃.pushing} : Finset TargetValueType) = {u, c₁.pushing} := by
  obtain ⟨u, huSt, hPrio, hDirNe⟩ := (mem_staPushActive_iff c₁).mp hc₁
  rw [StaPushCombi.isCompatible_iff] at hComp; rw [combiTVConstraints_iff] at hCon
  have huMem : u ∈ existing := hComp.2 u huSt
  have hpMem : c₁.pushing ∈ existing := hComp.1
  have huEq : tv u = s.eval u := (isEpsTight_zero_iff_eq tv s u).mp (hCon.1 u huSt huMem)
  have huW := (isWeaklySatisfied_and_isWeaklyViolated_iff_eq tv s u).mpr huEq
  let cU : StaPushCombi := ⟨none, u⟩; let cP : StaPushCombi := ⟨none, c₁.pushing⟩
  have hcUComp : cU.IsCompatible existing := ⟨huMem, fun _ h ↦ by simp [cU] at h⟩
  have hcPComp : cP.IsCompatible existing := ⟨hpMem, fun _ h ↦ by simp [cP] at h⟩
  have hcUCon : CombiTVConstraints existing cU 0 tv s := by
    rw [combiTVConstraints_iff]
    refine ⟨fun _ h ↦ by simp [cU] at h, fun _ ↦ huW.2, fun x hxM _ hxGt ↦ ?_⟩
    have hxGt' : u.priority < x.priority := by simpa [cU] using hxGt
    have hxNe : c₁.stable ≠ some x := by
      rw [huSt]; intro hEq; have hux := Option.some.inj hEq; subst hux; exact lt_irrefl _ hxGt'
    exact hCon.2.2 x hxM hxNe (hPrio.trans hxGt')
  have hcPCon : CombiTVConstraints existing cP 0 tv s := by
    rw [combiTVConstraints_iff]
    refine ⟨fun _ h ↦ by simp [cP] at h, fun _ ↦ hCon.2.1 hpMem, fun x hxM _ hxGt ↦ ?_⟩
    rcases eq_or_ne x u with rfl | hne
    · exact huW.1
    · exact hCon.2.2 x hxM (by rw [huSt]; exact fun hEq ↦ hne (Option.some.inj hEq).symm) hxGt
  have hNeUP : u ≠ c₁.pushing := fun hEq ↦ hDirNe (congrArg TargetValueType.direction hEq)
  cases hDirU : u.direction <;> cases hDirP : c₁.pushing.direction
  · exact absurd (hDirU.trans hDirP.symm) hDirNe
  · exact ⟨cU, (mem_staPushOpen_iff cU).mpr ⟨rfl, hDirU⟩,
      cP, (mem_staPushClosed_iff cP).mpr ⟨rfl, hDirP⟩,
      hcUComp, hcPComp, hcUCon, hcPCon, hNeUP, u, huSt, rfl⟩
  · exact ⟨cP, (mem_staPushOpen_iff cP).mpr ⟨rfl, hDirP⟩,
      cU, (mem_staPushClosed_iff cU).mpr ⟨rfl, hDirU⟩,
      hcPComp, hcUComp, hcPCon, hcUCon, hNeUP.symm, u, huSt, Finset.pair_comm c₁.pushing u⟩
  · exact absurd (hDirU.trans hDirP.symm) hDirNe

/-- Open-mode covering corollary: any physical state with `p_ℓ = p_r` satisfying an active
combination at `ε = 0` is covered by a basic-feasible open-mode variable assignment and an
open-mode target value combination. -/
theorem exists_basicFeasible_open_of_active
    {existing : Finset TargetValueType} {c₁ : StaPushCombi}
    {tv : TargetValueType → ℝ} {s : OperationPoint}
    (hs : s.IsPhysical) (hEq : s.pLeft = s.pRight)
    (hc₁ : c₁ ∈ staPushActive) (hComp : c₁.IsCompatible existing)
    (hCon : CombiTVConstraints existing c₁ 0 tv s) :
    ∃ v : BasicRegulatorPoint, ∃ c₂ ∈ staPushOpen,
      IsBasicRegulatorFeasible v ∧ v.mOp = 1 ∧ v.state = s ∧
      c₂.IsCompatible existing ∧ CombiTVConstraints existing c₂ 0 tv v.state := by
  obtain ⟨c₂, hc₂O, _, _, hc₂Comp, _, hc₂Con, _⟩ :=
    exists_open_closed_combi_of_active hc₁ hComp hCon
  have hv := IsBasicRegulatorFeasible.of_mode (m := .open) hs (fun h ↦ by cases h) (fun _ ↦ hEq)
    (fun h ↦ by cases h) (fun h ↦ by cases h)
  exact ⟨BasicRegulatorPoint.ofMode .open s, c₂, hc₂O, hv, by simp, rfl, hc₂Comp, hc₂Con⟩

/-- Closed-mode covering corollary: any physical state with `q = 0` satisfying an active
combination at `ε = 0` is covered by a basic-feasible closed-mode variable assignment and a
closed-mode target value combination. -/
theorem exists_basicFeasible_closed_of_active
    {existing : Finset TargetValueType} {c₁ : StaPushCombi}
    {tv : TargetValueType → ℝ} {s : OperationPoint}
    (hs : s.IsPhysical) (hFlow : s.flow = 0)
    (hc₁ : c₁ ∈ staPushActive) (hComp : c₁.IsCompatible existing)
    (hCon : CombiTVConstraints existing c₁ 0 tv s) :
    ∃ v : BasicRegulatorPoint, ∃ c₃ ∈ staPushClosed,
      IsBasicRegulatorFeasible v ∧ v.mCl = 1 ∧ v.state = s ∧
      c₃.IsCompatible existing ∧ CombiTVConstraints existing c₃ 0 tv v.state := by
  obtain ⟨_, _, c₃, hc₃C, _, hc₃Comp, _, hc₃Con, _⟩ :=
    exists_open_closed_combi_of_active hc₁ hComp hCon
  have hv := IsBasicRegulatorFeasible.of_mode (m := .closed) hs (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun _ ↦ hFlow) (fun h ↦ by cases h)
  exact ⟨BasicRegulatorPoint.ofMode .closed s, c₃, hc₃C, hv, by simp, rfl, hc₃Comp, hc₃Con⟩

/-- Sharpness of `ε = 0` for active-mode reduction: for every `ε > 0`, active-combination
feasibility fails to imply either closed-mode or open-mode combination coverage. -/
theorem not_exists_open_closed_combi_of_pos_eps {ε : ℝ} (hε : 0 < ε) :
    (∃ c₁ ∈ staPushActive, ∃ (tv : TargetValueType → ℝ) (s : OperationPoint),
      s.IsPhysical ∧ c₁.IsCompatible targetValueFinset ∧
      CombiTVConstraints targetValueFinset c₁ ε tv s ∧
      ¬ ∃ c₃ ∈ staPushClosed, CombiTVConstraints targetValueFinset c₃ ε tv s) ∧
    (∃ c₁ ∈ staPushActive, ∃ (tv : TargetValueType → ℝ) (s : OperationPoint),
      s.IsPhysical ∧ c₁.IsCompatible targetValueFinset ∧
      CombiTVConstraints targetValueFinset c₁ ε tv s ∧
      ¬ ∃ c₂ ∈ staPushOpen, CombiTVConstraints targetValueFinset c₂ ε tv s) := by
  let s : OperationPoint := ⟨50, 50, 10⟩
  have hs : s.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s]
  constructor
  · let c₁ : StaPushCombi := ⟨some .maxQ, .minQ⟩
    let tv : TargetValueType → ℝ := fun
      | .minPin => 40 | .maxPout => 60 | .maxPin => 60
      | .minPout => 40 | .maxQ => 10 * (1 + ε) | .minQ => 15
    refine ⟨c₁, by simp [staPushActive_def, c₁], tv, s, hs,
      ⟨mem_targetValueFinset _, fun _ _ ↦ mem_targetValueFinset _⟩, ?_, ?_⟩
    · rw [combiTVConstraints_iff]; refine ⟨fun u hu _ ↦ ?_, fun _ ↦ ?_, fun x _ _ _ ↦ ?_⟩
      · have : u = .maxQ := Option.some.inj (by simpa [c₁] using hu.symm)
        subst this; rw [isEpsTight_iff]; simp only [OperationPoint.eval_maxQ, tv, s]
        constructor <;> nlinarith
      · rw [isWeaklyViolated_iff]; simp only [c₁, TargetValueType.isLowerBound_minQ, ↓reduceIte,
          OperationPoint.eval_minQ, tv, s]; norm_num
      · cases x <;> rw [isWeaklySatisfied_iff] <;> simp [tv, s] <;> nlinarith
    · rintro ⟨c₃, hc₃C, hc₃Con⟩
      have hWV := ((combiTVConstraints_iff _ _ _ _ _).mp hc₃Con).2.1
        (mem_targetValueFinset c₃.pushing)
      rw [staPushClosed_def] at hc₃C; simp only [Finset.mem_insert, Finset.mem_singleton] at hc₃C
      rcases hc₃C with rfl | rfl | rfl <;>
        (rw [isWeaklyViolated_iff] at hWV; simp [tv, s] at hWV; linarith)
  · let c₁ : StaPushCombi := ⟨some .minPout, .maxQ⟩
    let tv : TargetValueType → ℝ := fun
      | .minPin => 40 | .maxPout => 60 | .maxPin => 60
      | .minPout => 50 * (1 - ε) | .maxQ => 5 | .minQ => 5
    refine ⟨c₁, by simp [staPushActive_def, c₁], tv, s, hs,
      ⟨mem_targetValueFinset _, fun _ _ ↦ mem_targetValueFinset _⟩, ?_, ?_⟩
    · rw [combiTVConstraints_iff]; refine ⟨fun u hu _ ↦ ?_, fun _ ↦ ?_, fun x _ hxNe hxGt ↦ ?_⟩
      · have : u = .minPout := Option.some.inj (by simpa [c₁] using hu.symm)
        subst this; rw [isEpsTight_iff]; simp only [OperationPoint.eval_minPout, tv, s]
        constructor <;> nlinarith
      · rw [isWeaklyViolated_iff]; simp only [c₁, TargetValueType.isLowerBound_maxQ,
          Bool.false_eq_true, ↓reduceIte, OperationPoint.eval_maxQ, tv, s]; norm_num
      · cases x <;> first | exact absurd rfl hxNe | (simp [c₁] at hxGt; done) |
          (rw [isWeaklySatisfied_iff]; simp [tv, s]; norm_num)
    · rintro ⟨c₂, hc₂O, hc₂Con⟩
      have hWV := ((combiTVConstraints_iff _ _ _ _ _).mp hc₂Con).2.1
        (mem_targetValueFinset c₂.pushing)
      rw [staPushOpen_def] at hc₂O; simp only [Finset.mem_insert, Finset.mem_singleton] at hc₂O
      rcases hc₂O with rfl | rfl | rfl <;>
        (rw [isWeaklyViolated_iff] at hWV; simp [tv, s] at hWV; linarith)

end StablePushingCombinations

end Papers.arxiv_2112_09622

end
